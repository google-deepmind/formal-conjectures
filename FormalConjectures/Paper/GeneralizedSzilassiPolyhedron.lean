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
# The generalized Szilassi problem

The tetrahedron and the Szilassi polyhedron are the known non-self-intersecting polyhedra in which
every pair of faces shares exactly one edge. The eight-faced examples of Mizhaev and of Röst–Vígh
have some pairs of faces sharing two edges, so they do not settle the exact-one-edge question.
Whether a non-self-intersecting polyhedron with more than seven faces can have every pair of faces
sharing exactly one edge remains open.

*References:*
* L. Szilassi, *Regular toroids*, Structural Topology 13 (1986), 69–80.
* G. Röst and V. Vígh, *A second eight-faced polyhedron in which every two faces share an edge*,
  arXiv:2609.32998, 2026.
-/

@[expose] public section

namespace GeneralizedSzilassiPolyhedron

open Metric

/-- Euclidean 3-space, with the Euclidean metric. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The plane with normal `n` and offset `c`. -/
def plane (n : R3) (c : ℝ) : Set R3 :=
  {x | inner ℝ n x = c}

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

/-- A simple closed polygonal curve is a finite cyclic sequence of at least three distinct
vertices whose consecutive segments meet only at their shared endpoints (and consecutive
edges are not collinear, so each segment is a maximal side of the polygon). -/
def IsSimplePolygonBoundary (p : List R3) (C : Set R3) : Prop :=
  3 ≤ p.length ∧ p.Nodup ∧
  (∀ i : Fin p.length,
    let a := p[i]
    let b := p[(i.val + 1) % p.length]'(Nat.mod_lt _ i.pos)
    let c := p[(i.val + 2) % p.length]'(Nat.mod_lt _ i.pos)
    ¬ Collinear ℝ ({a, b, c} : Set R3)) ∧
  (∀ i j : Fin p.length, i ≠ j →
    let a₁ := p[i]
    let b₁ := p[(i.val + 1) % p.length]'(Nat.mod_lt _ i.pos)
    let a₂ := p[j]
    let b₂ := p[(j.val + 1) % p.length]'(Nat.mod_lt _ i.pos)
    segment ℝ a₁ b₁ ∩ segment ℝ a₂ b₂ ⊆ ({a₁, b₁} : Set R3) ∩ ({a₂, b₂} : Set R3)) ∧
  C = ⋃ i : Fin p.length,
    segment ℝ p[i] (p[(i.val + 1) % p.length]'(Nat.mod_lt _ i.pos))

/-- The edges (sides) of a simple polygon given by its cyclic vertex list `p`. -/
def polygonEdges (p : List R3) : Set (Set R3) :=
  {E | ∃ i : Fin p.length,
    E = segment ℝ p[i] (p[(i.val + 1) % p.length]'(Nat.mod_lt _ i.pos))}

/-- Interior of a set relative to a plane. -/
def planarInterior (π : Set R3) (S : Set R3) : Set R3 :=
  {x ∈ S | ∃ ε > 0, ball x ε ∩ π ⊆ S}

/-- A face is a simple polygonal disk when its planar interior is nonempty and homeomorphic to an
open disk, and its planar frontier is a simple closed polygonal curve. -/
def IsPolygonalFace (F : Face) : Prop :=
  (planarInterior (plane F.normal F.offset) F.region).Nonempty ∧
  Nonempty ({x : R3 // x ∈ planarInterior (plane F.normal F.offset) F.region} ≃ₜ
    ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
  ∃ p : List R3, IsSimplePolygonBoundary p (planarFrontier (plane F.normal F.offset) F.region)

/-- `E` is a full edge (side) of the polygonal face `F`. -/
def IsFaceEdge (F : Face) (E : Set R3) : Prop :=
  ∃ p : List R3, IsSimplePolygonBoundary p (planarFrontier (plane F.normal F.offset) F.region) ∧
    E ∈ polygonEdges p

/-- An embedded closed surface: every point has a neighbourhood homeomorphic to a disk. -/
def IsEmbeddedSurface (S : Set R3) : Prop :=
  ∀ x ∈ S, ∃ U : Set R3, IsOpen U ∧ x ∈ U ∧
    Nonempty ({y : R3 // y ∈ U ∧ y ∈ S} ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- A non-self-intersecting polyhedron with planar polygonal faces. -/
structure Polyhedron where
  /-- The solid body. -/
  solid : Set R3
  /-- The finite set of faces. -/
  faces : Finset Face
  /-- The solid is compact. -/
  compact : IsCompact solid
  /-- The solid has nonempty interior. -/
  interior_nonempty : (interior solid).Nonempty
  /-- Every face is a polygonal disk. -/
  faces_polygonal : ∀ F ∈ faces, IsPolygonalFace F
  /-- The boundary is exactly the union of the faces. -/
  boundary_eq : frontier solid = ⋃ F ∈ faces, F.region
  /-- Distinct faces meet only along their planar boundaries. -/
  faces_meet_on_boundary :
    ∀ F ∈ faces, ∀ G ∈ faces, F ≠ G →
      F.region ∩ G.region ⊆
        planarFrontier (plane F.normal F.offset) F.region ∩
          planarFrontier (plane G.normal G.offset) G.region
  /-- Distinct faces lie in distinct supporting planes. -/
  distinct_planes :
    ∀ F ∈ faces, ∀ G ∈ faces, F ≠ G →
      plane F.normal F.offset ≠ plane G.normal G.offset
  /-- The boundary is an embedded surface. -/
  embedded : IsEmbeddedSurface (frontier solid)

/-- Two faces share exactly one edge when their intersection is a single full side of both
polygonal faces. -/
def SharesExactlyOneEdge (F G : Face) : Prop :=
  IsFaceEdge F (F.region ∩ G.region) ∧ IsFaceEdge G (F.region ∩ G.region)

/-- Every pair of distinct faces shares exactly one edge. -/
def EveryPairSharesExactlyOneEdge (P : Polyhedron) : Prop :=
  ∀ F ∈ P.faces, ∀ G ∈ P.faces, F ≠ G → SharesExactlyOneEdge F G

/--
**The generalized Szilassi problem.**

Is there a non-self-intersecting polyhedron with more than seven faces such that every pair of faces
shares exactly one edge?
-/
@[category research open, question, AMS 52]
theorem generalized_szilassi :
    ∃ P : Polyhedron, 7 < P.faces.card ∧ EveryPairSharesExactlyOneEdge P := by
  sorry

/-- A line segment is convex. -/
@[category test, AMS 52]
theorem segment_convex (a b : R3) : Convex ℝ (segment ℝ a b) :=
  convex_segment a b

/-- The endpoints of a segment lie on the segment. -/
@[category test, AMS 52]
theorem left_mem_segment (a b : R3) : a ∈ segment ℝ a b :=
  _root_.left_mem_segment ℝ a b

/-- Every plane is closed. -/
@[category test, AMS 52]
theorem plane_closed (n : R3) (c : ℝ) : IsClosed (plane n c) := by
  have hcont : Continuous fun x : R3 => inner ℝ n x :=
    continuous_const.inner continuous_id
  exact isClosed_eq hcont continuous_const

/-- A planar frontier lies in its plane. -/
@[category test, AMS 52]
theorem planarFrontier_subset_plane (π S : Set R3) : planarFrontier π S ⊆ π :=
  fun _ hx => hx.1

/-- Sharing exactly one edge is symmetric in the two faces. -/
@[category test, AMS 52]
theorem sharesExactlyOneEdge_comm {F G : Face} (h : SharesExactlyOneEdge F G) :
    SharesExactlyOneEdge G F := by
  simpa [SharesExactlyOneEdge, Set.inter_comm, and_comm] using h

end GeneralizedSzilassiPolyhedron
