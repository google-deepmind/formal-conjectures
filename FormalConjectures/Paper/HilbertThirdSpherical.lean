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
# Hilbert's third problem in spherical 3-space

In Euclidean 3-space, two polyhedra are scissors-congruent if and only if they have the same volume
and the same Dehn invariant. The corresponding statement in spherical 3-space is open: equal volume
and equal Dehn invariant are necessary for scissors congruence, and it is unknown whether they are
sufficient.

The statement below compares individual convex spherical polyhedra contained in open
hemispheres. Neumann's Conjecture 1.3 is stated on the spherical scissors congruence group,
whose elements are classes of finite polyhedral unions; that formulation is not formalized
here, and subdividing into convex pieces does not by itself reduce it to the pairwise
statement, since equality of total invariants need not imply piecewise equality.

*References:*
* Wikipedia, *Hilbert's third problem*,
  https://en.wikipedia.org/wiki/Hilbert%27s_third_problem.
* W. D. Neumann, *Hilbert's 3rd problem and invariants of 3-manifolds*,
  Geometry and Topology Monographs 1 (1998), 383–411.
* J. L. Dupont, *Scissors congruences, group homology and characteristic classes*, 2001.
-/

@[expose] public section

namespace HilbertThirdSpherical

open scoped TensorProduct
open MeasureTheory Metric

/-- Ambient Euclidean 4-space, with the Euclidean metric. -/
abbrev R4 := EuclideanSpace ℝ (Fin 4)

/-- Spherical 3-space: the unit sphere in Euclidean 4-space. -/
noncomputable abbrev S3 := sphere (0 : R4) 1

/-- The north pole. -/
noncomputable def northPole : S3 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm]
    simp⟩

/-- Spherical distance, the angle `arccos ⟨x,y⟩`. -/
noncomputable def sphereDist (x y : S3) : ℝ :=
  Real.arccos (inner ℝ (x : R4) (y : R4))

/-- The shorter geodesic segment joining two spherical points. -/
def sphereSegment (x y : S3) : Set S3 :=
  {z | sphereDist x z + sphereDist z y = sphereDist x y}

/-- A set is spherically convex when it contains the shorter geodesic between any two of its points. -/
def IsSphereConvex (S : Set S3) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, sphereSegment x y ⊆ S

/-- The spherical convex hull of a finite set of points. -/
def sphereConvexHull (V : Finset S3) : Set S3 :=
  ⋂₀ {S : Set S3 | IsSphereConvex S ∧ (V : Set S3) ⊆ S}

/-- A spherical polyhedron contained in an open hemisphere, with nonempty interior. -/
structure SphericalPolyhedron where
  /-- The underlying set of points. -/
  carrier : Set S3
  /-- A finite set whose spherical convex hull is the polyhedron. -/
  vertices : Finset S3
  /-- The carrier is the spherical convex hull of the vertices. -/
  carrier_eq : carrier = sphereConvexHull vertices
  /-- The polyhedron lies in an open hemisphere. -/
  in_hemisphere : ∃ p : S3, ∀ x ∈ carrier, 0 < inner ℝ (p : R4) (x : R4)
  /-- The polyhedron has nonempty interior in spherical 3-space. -/
  interior_nonempty : (interior carrier).Nonempty
  /-- Every listed vertex is extreme. -/
  vertex_extreme : ∀ v ∈ vertices, v ∉ sphereConvexHull (vertices.erase v)

/-- A bijection of spherical 3-space that preserves spherical distance. -/
def IsSphericalIsometry (f : S3 → S3) : Prop :=
  Function.Bijective f ∧ ∀ x y, sphereDist (f x) (f y) = sphereDist x y

/-- Spherical volume, the 3-dimensional Hausdorff measure of the carrier. -/
noncomputable def sphericalVolume (P : SphericalPolyhedron) : ℝ :=
  (Measure.hausdorffMeasure 3 ((↑) '' P.carrier : Set R4)).toReal

/-- Rational multiples of `π`. -/
noncomputable def piMultiples : AddSubgroup ℝ :=
  AddSubgroup.closure (Set.range fun q : ℚ => (q : ℝ) * Real.pi)

/-- Dihedral angles modulo rational multiples of `π`. -/
abbrev AngleMod := ℝ ⧸ piMultiples

/-- A spherical plane, cut out by a unit normal in the ambient space. -/
def spherePlane (n : R4) : Set S3 :=
  {p | inner ℝ (p : R4) n = 0}

/-- The closed half-space on the nonnegative side of the normal. -/
def sphereHalfSpace (n : R4) : Set S3 :=
  {p | 0 ≤ inner ℝ (p : R4) n}

/-- A plane supports the polyhedron when the polyhedron lies in one closed half-space. -/
def IsSupportingPlane (P : SphericalPolyhedron) (n : R4) : Prop :=
  ‖n‖ = 1 ∧ P.carrier ⊆ sphereHalfSpace n ∧ (P.carrier ∩ spherePlane n).Nonempty

/-- Lexicographic order on spherical coordinates, used to orient each edge once. -/
def coordLE (x y : S3) : Prop :=
  (x : R4) 0 < (y : R4) 0 ∨
    (x : R4) 0 = (y : R4) 0 ∧ ((x : R4) 1 < (y : R4) 1 ∨
      (x : R4) 1 = (y : R4) 1 ∧ ((x : R4) 2 < (y : R4) 2 ∨
        (x : R4) 2 = (y : R4) 2 ∧ (x : R4) 3 ≤ (y : R4) 3))

/-- Two vertices span an edge when the segment between them is a one-dimensional face of the
polyhedron, i.e. the intersection of the polyhedron with some supporting plane. This excludes
diagonals of polygonal facets, which lie on the boundary but are not faces. -/
def IsEdge (P : SphericalPolyhedron) (u v : S3) : Prop :=
  u ∈ P.vertices ∧ v ∈ P.vertices ∧ u ≠ v ∧
    ∃ n : R4, IsSupportingPlane P n ∧ P.carrier ∩ spherePlane n = sphereSegment u v

/-- The edges of a polyhedron, each recorded once with endpoints in coordinate order. -/
noncomputable def edges (P : SphericalPolyhedron) : Finset (S3 × S3) :=
  open scoped Classical in
  (P.vertices ×ˢ P.vertices).filter fun e => IsEdge P e.1 e.2 ∧ coordLE e.1 e.2

/-- Spherical length of an edge. -/
noncomputable def edgeLength (e : S3 × S3) : ℝ :=
  sphereDist e.1 e.2

/-- The interior dihedral angle at an edge, computed from the inward normals of the two
supporting planes that cut out the two two-dimensional faces incident to the edge: it is the
supplement of the angle between those inward normals. Requiring each plane to meet the
polyhedron in more than the edge excludes planes that support the polyhedron only along the
edge. -/
noncomputable def dihedralAngle (P : SphericalPolyhedron) (e : S3 × S3) : ℝ :=
  open scoped Classical in
  if h : ∃ n m : R4, IsSupportingPlane P n ∧ IsSupportingPlane P m ∧
      sphereSegment e.1 e.2 ⊆ spherePlane n ∧ sphereSegment e.1 e.2 ⊆ spherePlane m ∧
        ¬ P.carrier ∩ spherePlane n ⊆ sphereSegment e.1 e.2 ∧
          ¬ P.carrier ∩ spherePlane m ⊆ sphereSegment e.1 e.2 ∧
            spherePlane n ≠ spherePlane m then
    let n := h.choose
    let m := h.choose_spec.choose
    Real.pi - Real.arccos (max (-1) (min 1 (inner ℝ n m)))
  else 0

/-- The spherical Dehn invariant, the sum of edge length tensored with dihedral angle. -/
noncomputable def dehnInvariant (P : SphericalPolyhedron) : ℝ ⊗[ℤ] AngleMod :=
  open scoped Classical in
  ∑ e ∈ edges P, edgeLength e ⊗ₜ[ℤ] (dihedralAngle P e : AngleMod)

/-- Two polyhedra are scissors-congruent when they admit matching dissections into congruent pieces. -/
def ScissorsCongruent (P Q : SphericalPolyhedron) : Prop :=
  ∃ n : ℕ, ∃ piecesP piecesQ : Fin n → SphericalPolyhedron,
    (⋃ i, (piecesP i).carrier) = P.carrier ∧
      (⋃ i, (piecesQ i).carrier) = Q.carrier ∧
        (∀ i j, i ≠ j →
          interior (piecesP i).carrier ∩ interior (piecesP j).carrier = ∅) ∧
          (∀ i j, i ≠ j →
            interior (piecesQ i).carrier ∩ interior (piecesQ j).carrier = ∅) ∧
            ∀ i, ∃ f, IsSphericalIsometry f ∧ f '' (piecesP i).carrier = (piecesQ i).carrier

/--
**Hilbert's third problem in spherical 3-space.**

Must two spherical polyhedra with the same volume and the same Dehn invariant be scissors-congruent?
-/
@[category research open, question, AMS 51 52]
theorem hilbert_third_spherical :
    ∀ P Q : SphericalPolyhedron,
      sphericalVolume P = sphericalVolume Q →
        dehnInvariant P = dehnInvariant Q →
          ScissorsCongruent P Q := by
  sorry

/-- The north pole lies on the unit sphere. -/
@[category test, AMS 51 52]
theorem northPole_norm : ‖(northPole : R4)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp northPole.2

/-- Every spherical point is at distance zero from itself. -/
@[category test, AMS 51 52]
theorem sphereDist_self (x : S3) : sphereDist x x = 0 := by
  have hx : inner ℝ (x : R4) (x : R4) = 1 := by
    have hnorm : ‖(x : R4)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    simp [hnorm]
  simp [sphereDist]

/-- Spherical distance is symmetric. -/
@[category test, AMS 51 52]
theorem sphereDist_comm (x y : S3) : sphereDist x y = sphereDist y x := by
  simp [sphereDist, real_inner_comm]

/-- Every spherical polyhedron is scissors-congruent to itself. -/
@[category test, AMS 51 52]
theorem scissorsCongruent_refl (P : SphericalPolyhedron) : ScissorsCongruent P P := by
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
theorem dehnInvariant_of_edges_empty (P : SphericalPolyhedron) (h : edges P = ∅) :
    dehnInvariant P = 0 := by
  simp [dehnInvariant, h]

end HilbertThirdSpherical
