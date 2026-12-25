/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import FormalConjecturesUtil

/-!
# Flip-graph connectivity in three dimensions

A tetrahedralization of a finite point set in $\mathbb{R}^3$ partitions the convex hull into
tetrahedra that meet face to face and use every point. A $2$--$3$ flip replaces two tetrahedra
that share a face by the three tetrahedra spanning the same five points, and a $3$--$2$ flip is
the reverse move. The flip graph has a vertex for each tetrahedralization and an edge for each
flip.

Edelsbrunner, Preparata and West, and independently Joe, asked whether this graph is connected
whenever no four points are coplanar. The question is open for nine or more points. It is
connected for at most eight points, and Santos showed that the analogous graph can be
disconnected in dimension five.

*References:*
* [EPW90] Edelsbrunner, H., Preparata, F. P. and West, D. B. (1990). "Tetrahedrizing point sets
  in three dimensions." *J. Symbolic Comput.* 10, pp. 335--347.
* [Joe91] Joe, B. (1991). "Construction of three-dimensional Delaunay triangulations using local
  transformations." *Comput. Aided Geom. Design* 8, pp. 123--142.
* [TOPP 28](https://topp.openproblem.net/p28), flip graph connectivity in 3D
* [San00] Santos, F. (2000). "A point configuration whose space of triangulations is
  disconnected." *J. Amer. Math. Soc.* 13, pp. 611--637.
-/

@[expose] public section

noncomputable section

namespace FlipGraphConnectivityThree

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

noncomputable instance : DecidableEq Point := Classical.decEq _

/-- No four points of `P` are coplanar. -/
def InGeneralPosition (P : Finset Point) : Prop :=
  ∀ S ⊆ P, S.card = 4 → AffineIndependent ℝ ((↑) : S → Point)

/-- A full tetrahedralization of `P`: the tetrahedra use only points of `P`, every point of `P`
is a vertex, the tetrahedra cover the convex hull, and they meet face to face. -/
def IsTetrahedralization (P : Finset Point) (T : Finset (Finset Point)) : Prop :=
  (∀ S ∈ T, S ⊆ P ∧ S.card = 4) ∧
    (∀ p ∈ P, ∃ S ∈ T, p ∈ S) ∧
    (∀ x ∈ convexHull ℝ (P : Set Point), ∃ S ∈ T, x ∈ convexHull ℝ (S : Set Point)) ∧
    ∀ S ∈ T, ∀ U ∈ T,
      convexHull ℝ (S : Set Point) ∩ convexHull ℝ (U : Set Point) =
        convexHull ℝ ((S ∩ U : Finset Point) : Set Point)

/-- The four-point subsets of `A ∪ B` obtained by omitting one point of `A`. -/
def omitted (A B : Finset Point) : Finset (Finset Point) :=
  A.image fun a => (A ∪ B).erase a

/-- A geometric $2$--$3$ flip from `T` to `U`. The two points of `A` are the apexes and the three
points of `B` span the shared triangle. The segment between the apexes meets that triangle. -/
def IsTwoToThree (P : Finset Point) (T U : Finset (Finset Point)) : Prop :=
  ∃ A B : Finset Point,
    A ⊆ P ∧ B ⊆ P ∧ Disjoint A B ∧ A.card = 2 ∧ B.card = 3 ∧
      (convexHull ℝ (A : Set Point) ∩ convexHull ℝ (B : Set Point)).Nonempty ∧
      omitted A B ⊆ T ∧ Disjoint T (omitted B A) ∧
      U = (T \ omitted A B) ∪ omitted B A

/-- A flip is a $2$--$3$ move or a $3$--$2$ move. -/
def IsFlip (P : Finset Point) (T U : Finset (Finset Point)) : Prop :=
  IsTwoToThree P T U ∨ IsTwoToThree P U T

/-- Any two tetrahedralizations of `P` are joined by a finite sequence of flips. -/
def FlipConnected (P : Finset Point) : Prop :=
  ∀ T U, IsTetrahedralization P T → IsTetrahedralization P U →
    Relation.ReflTransGen (IsFlip P) T U

/-- A flip is symmetric. -/
@[category API, AMS 5]
theorem isFlip_comm {P : Finset Point} {T U : Finset (Finset Point)} :
    IsFlip P T U ↔ IsFlip P U T :=
  or_comm

/-- Four points are the unique four-point subset of themselves. -/
@[category API, AMS 5]
theorem eq_self_of_card_four {P S : Finset Point} (hP : P.card = 4) (hS : S ⊆ P)
    (hcard : S.card = 4) : S = P :=
  Finset.eq_of_subset_of_card_le hS (by omega)

/-- Four points in general position have the single tetrahedron on those points as a
tetrahedralization. -/
@[category API, AMS 5]
theorem isTetrahedralization_simplex {P : Finset Point} (hP : P.card = 4) :
    IsTetrahedralization P {P} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS
    simp only [Finset.mem_singleton] at hS
    subst hS
    exact ⟨subset_rfl, hP⟩
  · intro p hp
    exact ⟨P, Finset.mem_singleton_self P, hp⟩
  · intro x hx
    exact ⟨P, Finset.mem_singleton_self P, hx⟩
  · intro S hS U hU
    simp only [Finset.mem_singleton] at hS hU
    subst hS
    subst hU
    simp

/-- Four points in general position have only one tetrahedralization. -/
@[category API, AMS 5]
theorem tetrahedralization_unique_of_card_four {P : Finset Point} (hP : P.card = 4)
    {T : Finset (Finset Point)} (hT : IsTetrahedralization P T) : T = {P} := by
  have hsub : T ⊆ {P} := by
    intro S hS
    have hSP := hT.1 S hS
    exact Finset.mem_singleton.mpr (eq_self_of_card_four hP hSP.1 hSP.2)
  have hmem : P ∈ T := by
    have hpos : 0 < P.card := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    obtain ⟨S, hS, -⟩ := hT.2.1 p hp
    have hSP := hT.1 S hS
    rwa [eq_self_of_card_four hP hSP.1 hSP.2] at hS
  exact Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hmem, fun S hS => Finset.mem_singleton.mp (hsub hS)⟩

/-- If a point set has only one tetrahedralization, its flip graph is connected. -/
@[category API, AMS 5]
theorem flipConnected_of_unique {P : Finset Point}
    (huniq : ∀ T U, IsTetrahedralization P T → IsTetrahedralization P U → T = U) :
    FlipConnected P := by
  intro T U hT hU
  rw [huniq T U hT hU]

/--
**Flip-graph connectivity in three dimensions.**

If `P` is a finite set of at least four points in $\mathbb{R}^3$ with no four coplanar, is the
flip graph of the tetrahedralizations of `P` connected?
-/
@[category research open, question, AMS 5 52]
theorem flip_graph_connectivity_three :
    ∀ P : Finset Point, 4 ≤ P.card → InGeneralPosition P → FlipConnected P := by
  sorry

end FlipGraphConnectivityThree
