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
# Hilbert's third problem in hyperbolic 3-space

In Euclidean 3-space, two polyhedra are scissors-congruent if and only if they have the same volume
and the same Dehn invariant. The corresponding statement in hyperbolic 3-space is open: Dehn's
invariant remains an obstruction, and it is unknown whether volume and the Dehn invariant together
determine scissors congruence.

The statement below is the compact convex case: the inputs are compact convex hyperbolic
polyhedra (convex hulls of finitely many points). The formulation on the scissors congruence
group, whose generators include finite unions of simplices ([Dupont, §1](https://webusers.imj-prg.fr/~julien.marche/Ref_GL_GT/Dupont_Scissors_congruences.pdf#page=14)),
is not formalized here.

*References:*
* Wikipedia, *Hilbert's third problem*,
  https://en.wikipedia.org/wiki/Hilbert%27s_third_problem.
* W. D. Neumann, *Hilbert's 3rd problem and invariants of 3-manifolds*,
  Geometry and Topology Monographs 1 (1998), 383–411.
* J. L. Dupont, *Scissors congruences, group homology and characteristic classes*, 2001.
* C. Malkiewich, *On higher scissors congruence*, arXiv:2210.08082, 2026.
-/

@[expose] public section

namespace HilbertThirdHyperbolic

open scoped TensorProduct
open MeasureTheory

/-- Minkowski space with signature `(-,+,+,+)`. -/
abbrev Vec4 := Fin 4 → ℝ

/-- The Lorentz product of signature `(-,+,+,+)`. -/
def lorentz (x y : Vec4) : ℝ :=
  -x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

/-- A point of the hyperboloid model of hyperbolic 3-space. -/
def IsHyperbolicPoint (x : Vec4) : Prop :=
  lorentz x x = -1 ∧ 0 < x 0

/-- Hyperbolic 3-space in the hyperboloid model. -/
abbrev H3 := {x : Vec4 // IsHyperbolicPoint x}

/-- The base point `(1,0,0,0)`. -/
def origin : H3 :=
  ⟨fun i => if i = 0 then 1 else 0, by
    constructor
    · simp [lorentz]
    · simp⟩

/-- Hyperbolic distance, `arcosh (-⟨x,y⟩)`. -/
noncomputable def hypDist (x y : H3) : ℝ :=
  Real.arcosh (-lorentz x.1 y.1)

/-- The geodesic segment joining two points. -/
def hypSegment (x y : H3) : Set H3 :=
  {z | hypDist x z + hypDist z y = hypDist x y}

/-- A set is hyperbolically convex when it contains the geodesic between any two of its points. -/
def IsHypConvex (S : Set H3) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, hypSegment x y ⊆ S

/-- The hyperbolic convex hull of a finite set of points. -/
def hypConvexHull (V : Finset H3) : Set H3 :=
  ⋂₀ {S : Set H3 | IsHypConvex S ∧ (V : Set H3) ⊆ S}

/-- A compact hyperbolic polyhedron with nonempty interior. -/
structure HyperbolicPolyhedron where
  /-- The underlying set of points. -/
  carrier : Set H3
  /-- A finite set whose hyperbolic convex hull is the polyhedron. -/
  vertices : Finset H3
  /-- The carrier is the hyperbolic convex hull of the vertices. -/
  carrier_eq : carrier = hypConvexHull vertices
  /-- The polyhedron has nonempty interior in hyperbolic 3-space. -/
  interior_nonempty : (interior carrier).Nonempty
  /-- Every listed vertex is extreme. -/
  vertex_extreme : ∀ v ∈ vertices, v ∉ hypConvexHull (vertices.erase v)

/-- A bijection of hyperbolic 3-space that preserves hyperbolic distance. -/
def IsHyperbolicIsometry (f : H3 → H3) : Prop :=
  Function.Bijective f ∧ ∀ x y, hypDist (f x) (f y) = hypDist x y

/-- The spatial coordinates `(x₁,x₂,x₃)` of a hyperboloid point. -/
def spatial (p : H3) : Fin 3 → ℝ :=
  fun i => p.1 i.succ

/-- The hyperbolic volume density in spatial coordinates. -/
noncomputable def volumeDensity (v : Fin 3 → ℝ) : ℝ :=
  (Real.sqrt (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2))⁻¹

/-- Hyperbolic volume, the integral of `dx₁ dx₂ dx₃ / x₀` over the spatial projection. -/
noncomputable def hyperbolicVolume (P : HyperbolicPolyhedron) : ℝ :=
  ∫ v in spatial '' P.carrier, volumeDensity v

/-- Rational multiples of `π`. -/
noncomputable def piMultiples : AddSubgroup ℝ :=
  AddSubgroup.closure (Set.range fun q : ℚ => (q : ℝ) * Real.pi)

/-- Dihedral angles modulo rational multiples of `π`. -/
abbrev AngleMod := ℝ ⧸ piMultiples

/-- A hyperbolic plane, cut out by a spacelike normal. -/
def hypPlane (n : Vec4) : Set H3 :=
  {p | lorentz p.1 n = 0}

/-- The closed half-space on the nonpositive side of the normal. -/
def hypHalfSpace (n : Vec4) : Set H3 :=
  {p | lorentz p.1 n ≤ 0}

/-- A plane supports the polyhedron along a face when the polyhedron lies in one closed half-space. -/
def IsSupportingPlane (P : HyperbolicPolyhedron) (n : Vec4) : Prop :=
  lorentz n n = 1 ∧ P.carrier ⊆ hypHalfSpace n ∧ (P.carrier ∩ hypPlane n).Nonempty

/-- Two vertices span an edge when the segment between them is a one-dimensional face of the
polyhedron, i.e. the intersection of the polyhedron with some supporting plane. This excludes
diagonals of polygonal facets, which lie on the boundary but are not faces. -/
def IsEdge (P : HyperbolicPolyhedron) (u v : H3) : Prop :=
  u ∈ P.vertices ∧ v ∈ P.vertices ∧ u ≠ v ∧
    ∃ n : Vec4, IsSupportingPlane P n ∧ P.carrier ∩ hypPlane n = hypSegment u v

/-- Lexicographic order on hyperboloid coordinates, used to orient each edge once. -/
def coordLE (x y : H3) : Prop :=
  x.1 0 < y.1 0 ∨
    x.1 0 = y.1 0 ∧ (x.1 1 < y.1 1 ∨
      x.1 1 = y.1 1 ∧ (x.1 2 < y.1 2 ∨
        x.1 2 = y.1 2 ∧ x.1 3 ≤ y.1 3))

/-- The edges of a polyhedron, each recorded once with endpoints in coordinate order. -/
noncomputable def edges (P : HyperbolicPolyhedron) : Finset (H3 × H3) :=
  open scoped Classical in
  (P.vertices ×ˢ P.vertices).filter fun e => IsEdge P e.1 e.2 ∧ coordLE e.1 e.2

/-- Hyperbolic length of an edge. -/
noncomputable def edgeLength (e : H3 × H3) : ℝ :=
  hypDist e.1 e.2

/-- The interior dihedral angle at an edge, computed from the outward normals of the two
supporting planes that cut out the two two-dimensional faces incident to the edge. Requiring
each plane to meet the polyhedron in more than the edge excludes planes that support the
polyhedron only along the edge. -/
noncomputable def dihedralAngle (P : HyperbolicPolyhedron) (e : H3 × H3) : ℝ :=
  open scoped Classical in
  if h : ∃ n m : Vec4, IsSupportingPlane P n ∧ IsSupportingPlane P m ∧
      hypSegment e.1 e.2 ⊆ hypPlane n ∧ hypSegment e.1 e.2 ⊆ hypPlane m ∧
        ¬ P.carrier ∩ hypPlane n ⊆ hypSegment e.1 e.2 ∧
          ¬ P.carrier ∩ hypPlane m ⊆ hypSegment e.1 e.2 ∧
            hypPlane n ≠ hypPlane m then
    let n := h.choose
    let m := h.choose_spec.choose
    Real.arccos (max (-1) (min 1 (-lorentz n m)))
  else 0

/-- The hyperbolic Dehn invariant, the sum of edge length tensored with dihedral angle. -/
noncomputable def dehnInvariant (P : HyperbolicPolyhedron) : ℝ ⊗[ℤ] AngleMod :=
  open scoped Classical in
  ∑ e ∈ edges P, edgeLength e ⊗ₜ[ℤ] (dihedralAngle P e : AngleMod)

/-- Two polyhedra are scissors-congruent when they admit matching dissections into congruent pieces. -/
def ScissorsCongruent (P Q : HyperbolicPolyhedron) : Prop :=
  ∃ n : ℕ, ∃ piecesP piecesQ : Fin n → HyperbolicPolyhedron,
    (⋃ i, (piecesP i).carrier) = P.carrier ∧
      (⋃ i, (piecesQ i).carrier) = Q.carrier ∧
        (∀ i j, i ≠ j →
          interior (piecesP i).carrier ∩ interior (piecesP j).carrier = ∅) ∧
          (∀ i j, i ≠ j →
            interior (piecesQ i).carrier ∩ interior (piecesQ j).carrier = ∅) ∧
            ∀ i, ∃ f, IsHyperbolicIsometry f ∧ f '' (piecesP i).carrier = (piecesQ i).carrier

/--
**Hilbert's third problem in hyperbolic 3-space.**

Must two hyperbolic polyhedra with the same volume and the same Dehn invariant be scissors-congruent?
-/
@[category research open, question, AMS 51 52]
theorem hilbert_third_hyperbolic :
    ∀ P Q : HyperbolicPolyhedron,
      hyperbolicVolume P = hyperbolicVolume Q →
        dehnInvariant P = dehnInvariant Q →
          ScissorsCongruent P Q := by
  sorry

/-- The base point lies on the hyperboloid. -/
@[category test, AMS 51 52]
theorem origin_lorentz : lorentz origin.1 origin.1 = -1 :=
  origin.2.1

/-- Every point is at hyperbolic distance zero from itself. -/
@[category test, AMS 51 52]
theorem hypDist_self (x : H3) : hypDist x x = 0 := by
  have hx : lorentz x.1 x.1 = -1 := x.2.1
  simp [hypDist, hx]

/-- The hyperbolic volume density is positive. -/
@[category test, AMS 51 52]
theorem volumeDensity_pos (v : Fin 3 → ℝ) : 0 < volumeDensity v := by
  have h : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by positivity
  exact inv_pos.2 (Real.sqrt_pos.2 h)

/-- Every hyperbolic polyhedron is scissors-congruent to itself. -/
@[category test, AMS 51 52]
theorem scissorsCongruent_refl (P : HyperbolicPolyhedron) : ScissorsCongruent P P := by
  refine ⟨1, fun _ => P, fun _ => P, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp
  · ext x
    simp
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  · intro i
    refine ⟨id, ⟨Function.bijective_id, ?_⟩, ?_⟩
    · intro x y
      rfl
    · simp

/-- The Dehn invariant vanishes when the edge set is empty. -/
@[category test, AMS 51 52]
theorem dehnInvariant_of_edges_empty (P : HyperbolicPolyhedron) (h : edges P = ∅) :
    dehnInvariant P = 0 := by
  simp [dehnInvariant, h]

end HilbertThirdHyperbolic
