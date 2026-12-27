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
# Holyhedra with fewer than 100 faces

Conway asked whether there is a finite polyhedron in Euclidean 3-space whose every face is a closed
connected planar region with multiply connected (path connected but not simply connected)
relative interior. Vinson constructed the first
example. Conway and Vinson expected an example with fewer than 100 faces. The smallest known
non-self-intersecting example has 476 faces. Whether a non-self-intersecting holyhedron with fewer
than 100 faces exists remains open.

*References:*
* J. H. Conway, introduction to J. Vinson, *On holyhedra*, Discrete Comput. Geom. 24 (2000),
  85–104.
* Wikipedia, *Holyhedron*, https://en.wikipedia.org/wiki/Holyhedron.
-/

@[expose] public section

namespace Holyhedron

open Metric

/-- Euclidean 3-space. -/
abbrev R3 := Fin 3 → ℝ

/-- The standard pairing on coordinates. -/
def dot (a x : R3) : ℝ :=
  ∑ i, a i * x i

/-- The plane with normal `n` and offset `c`. -/
def plane (n : R3) (c : ℝ) : Set R3 :=
  {x | dot n x = c}

/-- The line segment joining two points. -/
def segment (a b : R3) : Set R3 :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • a + t • b}

/-- A closed polygonal curve is a finite closed chain of straight segments. -/
def IsClosedPolygonalCurve (C : Set R3) : Prop :=
  ∃ n : ℕ, ∃ p : Fin (n + 1) → R3, p 0 = p (Fin.last n) ∧
    C = ⋃ i : Fin n, segment (p i.castSucc) (p i.succ)

/-- A planar face: a closed connected region contained in one plane. -/
structure Face where
  /-- A normal vector of the supporting plane. -/
  normal : R3
  /-- The offset of the supporting plane. -/
  offset : ℝ
  /-- The point set of the face. -/
  region : Set R3
  /-- The normal is nonzero. -/
  normal_ne : normal ≠ 0
  /-- The face lies in its plane. -/
  planar : region ⊆ plane normal offset
  /-- The face is closed. -/
  closed : IsClosed region
  /-- The face is connected. -/
  connected : IsConnected region

/-- Frontier of a set relative to a plane. -/
def planarFrontier (π : Set R3) (S : Set R3) : Set R3 :=
  {x ∈ π | ∀ ε > 0,
    (ball x ε ∩ π ∩ S).Nonempty ∧ (ball x ε ∩ π ∩ Sᶜ).Nonempty}

/-- A face is polygonal when its planar boundary is a finite union of closed polygonal curves. -/
def IsPolygonalFace (F : Face) : Prop :=
  ∃ curves : Finset (Set R3),
    (∀ C ∈ curves, IsClosedPolygonalCurve C) ∧
      planarFrontier (plane F.normal F.offset) F.region = ⋃ C ∈ curves, C

/-- Relative interior of a face inside its plane. -/
def relativeInterior (F : Face) : Set R3 :=
  {x ∈ F.region | ∃ ε > 0, ball x ε ∩ plane F.normal F.offset ⊆ F.region}

/-- A set is multiply connected when it is path connected but not simply connected. Requiring
path connectedness excludes faces whose pieces are joined only at points, such as two squares
meeting at a corner, which Conway does not count as a single face. -/
def MultiplyConnected (U : Set R3) : Prop :=
  IsPathConnected U ∧ ¬ SimplyConnectedSpace U

/-- The complement of a face inside its plane. -/
def planarComplement (F : Face) : Set R3 :=
  plane F.normal F.offset \ F.region

/-- A connected component of the planar complement of a face. -/
def IsPlanarComponent (F : Face) (H : Set R3) : Prop :=
  H ⊆ planarComplement F ∧ IsConnected H ∧
    ∀ K, H ⊆ K → K ⊆ planarComplement F → IsConnected K → K = H

/-- The unbounded component of the planar complement. -/
def IsUnboundedComponent (F : Face) (U : Set R3) : Prop :=
  IsPlanarComponent F U ∧ ¬ Bornology.IsBounded U

/-- The outer boundary is the planar boundary of the unbounded complementary component. -/
def outerBoundary (F : Face) : Set R3 :=
  ⋃ U ∈ {U | IsUnboundedComponent F U}, planarFrontier (plane F.normal F.offset) U

/-- A hole is a bounded connected component of the planar complement of the face. -/
def IsHole (F : Face) (H : Set R3) : Prop :=
  IsPlanarComponent F H ∧ Bornology.IsBounded H

/-- The planar frontier of a hole is disjoint from the outer boundary of the face. -/
def HolesAvoidOuterBoundary (F : Face) : Prop :=
  ∀ H, IsHole F H →
    Disjoint (planarFrontier (plane F.normal F.offset) H) (outerBoundary F)

/-- An embedded closed surface: every point has a neighbourhood homeomorphic to a disk. -/
def IsEmbeddedSurface (S : Set R3) : Prop :=
  ∀ x ∈ S, ∃ U : Set R3, IsOpen U ∧ x ∈ U ∧
    Nonempty ({x : R3 // x ∈ U ∧ x ∈ S} ≃ₜ ball (0 : Fin 2 → ℝ) 1)

/-- A non-self-intersecting polyhedron is a compact solid whose boundary is a finite union of faces
and an embedded surface. -/
structure Polyhedron where
  /-- The solid body. -/
  solid : Set R3
  /-- The finite set of faces. -/
  faces : Finset Face
  /-- The solid is compact. -/
  compact : IsCompact solid
  /-- The solid has nonempty interior. -/
  interior_nonempty : (interior solid).Nonempty
  /-- Every face is polygonal. -/
  faces_polygonal : ∀ F ∈ faces, IsPolygonalFace F
  /-- The boundary is exactly the union of the polygonal faces. -/
  boundary_eq : frontier solid = ⋃ F ∈ faces, F.region
  /-- Distinct faces meet only along their planar boundaries. -/
  faces_meet_on_boundary :
    ∀ F ∈ faces, ∀ G ∈ faces, F ≠ G →
      F.region ∩ G.region ⊆
        planarFrontier (plane F.normal F.offset) F.region ∩
          planarFrontier (plane G.normal G.offset) G.region
  /-- The boundary is an embedded surface, so the polyhedron does not intersect itself. -/
  embedded : IsEmbeddedSurface (frontier solid)

/-- The number of faces. -/
def faceCount (P : Polyhedron) : ℕ :=
  P.faces.card

/-- A holyhedron is a non-self-intersecting polyhedron whose every face has multiply connected
relative interior, with hole boundaries disjoint from the outer boundary. -/
def IsHolyhedron (P : Polyhedron) : Prop :=
  ∀ F ∈ P.faces, MultiplyConnected (relativeInterior F) ∧ HolesAvoidOuterBoundary F

/--
**Holyhedra with fewer than 100 faces.**

Is there a non-self-intersecting holyhedron with fewer than 100 faces?
-/
@[category research open, question, AMS 52]
theorem holyhedron_under_100_faces :
    ∃ P : Polyhedron, IsHolyhedron P ∧ faceCount P < 100 := by
  sorry

/-- The coordinate pairing is symmetric. -/
@[category test, AMS 52]
theorem dot_comm (a x : R3) : dot a x = dot x a := by
  simp [dot, mul_comm]

/-- Every plane is closed. -/
@[category test, AMS 52]
theorem plane_closed (n : R3) (c : ℝ) : IsClosed (plane n c) := by
  have hcont : Continuous fun x : R3 => dot n x := by
    unfold dot
    fun_prop
  exact isClosed_eq hcont continuous_const

/-- The relative interior of a face lies in the face. -/
@[category test, AMS 52]
theorem relativeInterior_subset (F : Face) : relativeInterior F ⊆ F.region :=
  fun _ hx => hx.1

/-- The empty set is not multiply connected. -/
@[category test, AMS 52]
theorem not_multiplyConnected_empty : ¬ MultiplyConnected (∅ : Set R3) :=
  fun h => h.1.nonempty.ne_empty rfl

/-- A planar frontier lies in its plane. -/
@[category test, AMS 52]
theorem planarFrontier_subset_plane (π S : Set R3) : planarFrontier π S ⊆ π :=
  fun _ hx => hx.1

end Holyhedron
