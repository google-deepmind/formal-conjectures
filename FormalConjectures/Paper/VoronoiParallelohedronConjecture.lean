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
# Voronoi's conjecture on parallelohedra

A $d$-dimensional parallelohedron is a convex polytope whose translates by a lattice tile
$\mathbb{R}^d$ face-to-face. Voronoi conjectured that every parallelohedron is affinely equivalent
to the Dirichlet–Voronoi cell of some lattice. The conjecture is proved for $d \le 5$; see
A. Garber, *Inventiones Mathematicae* 240 (2025), 587–622, arXiv:1906.05193. It remains open
for $d \ge 6$.

*References:*
* G. Voronoi, *Nouvelles applications des paramètres continus à la théorie des formes
  quadratiques*, J. reine angew. Math. 134 (1908), 198–287.
* A. Garber, *Voronoi conjecture for five-dimensional parallelohedra*, Invent. Math. 240 (2025),
  587–622, arXiv:1906.05193.
-/

@[expose] public section

open scoped BigOperators

namespace VoronoiParallelohedronConjecture

/-- Euclidean space of dimension `d`. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A full-rank lattice, recorded by a basis of $\mathbb{R}^d$. -/
abbrev Lattice (d : ℕ) := Module.Basis (Fin d) ℝ (Space d)

/-- The lattice point with integer coordinates `z`. -/
noncomputable def latticePoint {d : ℕ} (b : Lattice d) (z : Fin d → ℤ) : Space d :=
  ∑ i, (z i : ℝ) • b i

/-- The Dirichlet–Voronoi cell of the lattice with basis `b`. -/
def voronoiCell {d : ℕ} (b : Lattice d) : Set (Space d) :=
  {x | ∀ z : Fin d → ℤ, ‖x‖ ≤ ‖x - latticePoint b z‖}

/-- A convex polytope is the convex hull of a finite set. -/
def IsPolytope {d : ℕ} (P : Set (Space d)) : Prop :=
  ∃ s : Finset (Space d), P = convexHull ℝ (s : Set (Space d))

/-- A face of `P` is the intersection of `P` with a supporting hyperplane. -/
def IsFace {d : ℕ} (P F : Set (Space d)) : Prop :=
  F ⊆ P ∧ ∃ (a : Space d) (c : ℝ),
    (∀ x ∈ P, inner ℝ a x ≤ c) ∧ F = P ∩ {x | inner ℝ a x = c}

/-- The translate of `P` by the lattice point `z`. -/
noncomputable def translate {d : ℕ} (b : Lattice d) (P : Set (Space d)) (z : Fin d → ℤ) :
    Set (Space d) :=
  (fun x => x + latticePoint b z) '' P

/-- Lattice translates of `P` tile space face-to-face. -/
def TilesFaceToFace {d : ℕ} (b : Lattice d) (P : Set (Space d)) : Prop :=
  (⋃ z : Fin d → ℤ, translate b P z) = Set.univ ∧
    (∀ z w, z ≠ w → Disjoint (interior (translate b P z)) (interior (translate b P w))) ∧
      ∀ z w, z ≠ w →
        IsFace (translate b P z) (translate b P z ∩ translate b P w) ∧
          IsFace (translate b P w) (translate b P z ∩ translate b P w)

/-- A parallelohedron is a full-dimensional polytope that tiles face-to-face by some lattice. -/
def IsParallelohedron (d : ℕ) (P : Set (Space d)) : Prop :=
  IsPolytope P ∧ (interior P).Nonempty ∧ ∃ b : Lattice d, TilesFaceToFace b P

/-- An affine image of `P`. -/
def AffineImage {d : ℕ} (P : Set (Space d)) : Set (Space d) → Prop :=
  fun Q => ∃ (L : Space d ≃L[ℝ] Space d) (t : Space d), Q = (fun x => L x + t) '' P

/--
**Voronoi's conjecture.**

For $d \ge 6$, every $d$-dimensional parallelohedron is affinely equivalent to the
Dirichlet–Voronoi cell of some lattice.
-/
@[category research open, AMS 52]
theorem voronoi_parallelohedron_conjecture (d : ℕ) (hd : 6 ≤ d) (P : Set (Space d))
    (hP : IsParallelohedron d P) :
    ∃ b : Lattice d, AffineImage P (voronoiCell b) := by
  sorry

/-- The origin belongs to every Dirichlet–Voronoi cell. -/
@[category test, AMS 52]
theorem zero_mem_voronoiCell {d : ℕ} (b : Lattice d) : (0 : Space d) ∈ voronoiCell b := by
  intro z
  simp

/-- Membership in a Voronoi cell is a closed half-space condition. -/
@[category test, AMS 52]
lemma mem_voronoiCell_iff {d : ℕ} (b : Lattice d) (x : Space d) :
    x ∈ voronoiCell b ↔
      ∀ z : Fin d → ℤ, 2 * inner ℝ x (latticePoint b z) ≤ ‖latticePoint b z‖ ^ 2 := by
  constructor
  · intro hx z
    have h := hx z
    have hsq : ‖x‖ ^ 2 ≤ ‖x - latticePoint b z‖ ^ 2 :=
      sq_le_sq.2 (by simpa [abs_of_nonneg (norm_nonneg _)] using h)
    have hexp : ‖x - latticePoint b z‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * inner ℝ x (latticePoint b z) + ‖latticePoint b z‖ ^ 2 := by
      rw [norm_sub_sq_real]
    linarith
  · intro hx z
    have hsq : ‖x‖ ^ 2 ≤ ‖x - latticePoint b z‖ ^ 2 := by
      have hexp : ‖x - latticePoint b z‖ ^ 2 =
          ‖x‖ ^ 2 - 2 * inner ℝ x (latticePoint b z) + ‖latticePoint b z‖ ^ 2 := by
        rw [norm_sub_sq_real]
      linarith [hx z]
    have habs : |‖x‖| ≤ |‖x - latticePoint b z‖| := (sq_le_sq).1 hsq
    simpa [abs_of_nonneg (norm_nonneg _)] using habs

/-- Every Dirichlet–Voronoi cell is convex. -/
@[category test, AMS 52]
theorem voronoiCell_convex {d : ℕ} (b : Lattice d) : Convex ℝ (voronoiCell b) := by
  intro x hx y hy s t hs ht hst
  rw [mem_voronoiCell_iff] at hx hy ⊢
  intro z
  have hx' := hx z
  have hy' := hy z
  have hinner :
      inner ℝ (s • x + t • y) (latticePoint b z) =
        s * inner ℝ x (latticePoint b z) + t * inner ℝ y (latticePoint b z) := by
    simp [inner_add_left, inner_smul_left]
  rw [hinner]
  nlinarith

/-- The identity affine map preserves every set. -/
@[category test, AMS 52]
theorem affine_id_image {d : ℕ} (P : Set (Space d)) :
    AffineImage P P := by
  refine ⟨ContinuousLinearEquiv.refl ℝ (Space d), 0, ?_⟩
  simp

end VoronoiParallelohedronConjecture
