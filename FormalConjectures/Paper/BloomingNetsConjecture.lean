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
# Blooming nets of convex polyhedra

A net of a convex polyhedron is obtained by cutting the surface so that the uncut part is
connected and simply connected, then unfolding the cut surface into a nonoverlapping planar
polygon with uncut edges kept glued. Cuts may in general pass through the interior of a facet.
This file formalizes the restricted question for *edge unfoldings*, where every cut runs along
edges of the polyhedron, so that the uncut dual edges form a spanning tree of the
facets. A blooming is a continuous motion of that cut surface, with every
face kept rigid and uncut edges kept glued, from the polyhedron to a flat nonoverlapping placement
of the net. Demaine, Demaine, Hart, Iacono, Langerman, and O'Rourke proved in 2009 that every
convex polyhedron has some net that blooms. It remains unknown whether every net of every convex
polyhedron has a blooming. The 2026 result on prismatoids treats only that special class.

The 2011 theorem produces some blooming net whose cuts may pass through facets, so it does not
settle the edge-unfolding question formalized here. For prismatoids, the 2026 result gives a
blooming edge unfolding, which is an existence result for some edge unfolding rather than for
every edge unfolding.

*References:*
* E. D. Demaine, M. L. Demaine, V. Hart, J. Iacono, S. Langerman, and J. O'Rourke,
  *Continuous blooming of convex polyhedra*, Graphs Combin. 27 (2011), 363–376.
* Wikipedia, *Blooming (geometry)*, status as of 12 December 2026.
* E. D. Demaine and J. O'Rourke, *Edge unfolding and continuous blooming of convex prismatoids*,
  arXiv:2612.32785, 2026.
-/

@[expose] public section

namespace BloomingNetsConjecture

/-- Ambient Euclidean space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A convex polyhedron is the convex hull of a finite set with nonempty interior. -/
def IsConvexPolyhedron (P : Set R3) : Prop :=
  ∃ s : Finset R3, P = convexHull ℝ (s : Set R3) ∧ (interior P).Nonempty

/-- A face is the intersection of the polyhedron with a supporting plane. -/
def IsFace (P F : Set R3) : Prop :=
  F.Nonempty ∧ F ⊆ P ∧ ∃ (a : R3) (c : ℝ), a ≠ 0 ∧
    (∀ x ∈ P, inner ℝ a x ≤ c) ∧ F = P ∩ {x | inner ℝ a x = c}

/-- A facet is a face containing three noncollinear points. -/
def IsFacet (P F : Set R3) : Prop :=
  IsFace P F ∧ ∃ x y z, x ∈ F ∧ y ∈ F ∧ z ∈ F ∧ ¬ Collinear ℝ ({x, y, z} : Set R3)

/-- Two facets are adjacent when their intersection contains two distinct points. -/
def AdjacentFacets (F G : Set R3) : Prop :=
  F ≠ G ∧ ∃ x y, x ∈ F ∩ G ∧ y ∈ F ∩ G ∧ x ≠ y

/-- An uncut dual edge joins adjacent facets that are not separated by the cut. -/
def UncutAdjacent (P : Set R3) (cut : Set (Set R3 × Set R3)) (F G : Set R3) : Prop :=
  IsFacet P F ∧ IsFacet P G ∧ AdjacentFacets F G ∧ (F, G) ∉ cut

/-- The cut is an undirected set of dual edges. -/
def SymmetricCut (cut : Set (Set R3 × Set R3)) : Prop :=
  ∀ F G, (F, G) ∈ cut ↔ (G, F) ∈ cut

/-- The uncut dual edges form a spanning tree of the facets. -/
def IsUnfoldingCut (P : Set R3) (cut : Set (Set R3 × Set R3)) : Prop :=
  SymmetricCut cut ∧
    (∀ e ∈ cut, IsFacet P e.1 ∧ IsFacet P e.2 ∧ AdjacentFacets e.1 e.2) ∧
      (∀ F G, IsFacet P F → IsFacet P G →
        Relation.ReflTransGen (UncutAdjacent P cut) F G) ∧
        ¬ ∃ (n : ℕ) (v : Fin (n + 3) → Set R3),
          Function.Injective v ∧
            (∀ i : Fin (n + 2), UncutAdjacent P cut (v i.castSucc) (v i.succ)) ∧
              UncutAdjacent P cut (v (Fin.last (n + 2))) (v 0)

/-- An orientation-preserving rigid placement of a facet. -/
def RigidPlacement (F : Set R3) (f : R3 → R3) : Prop :=
  ∃ e : R3 ≃ₗᵢ[ℝ] R3, ∃ t : R3,
    LinearMap.det (e.toLinearEquiv : R3 →ₗ[ℝ] R3) = 1 ∧ ∀ x ∈ F, f x = e x + t

/-- Distinct placed facets do not overlap: the images of their relative interiors are disjoint.
Boundary contact is allowed. Separation by a plane through both facets, as for coplanar facets
of a flat placement, does not by itself rule out overlap, so the condition is stated with
relative interiors, that is, interiors in the affine hull of each facet. -/
def Nonoverlapping (P : Set R3) (place : Set R3 → R3 → R3) : Prop :=
  ∀ F G, IsFacet P F → IsFacet P G → F ≠ G →
    Disjoint (place F '' intrinsicInterior ℝ F) (place G '' intrinsicInterior ℝ G)

/-- Uncut edges stay glued. -/
def EdgesGlued (P : Set R3) (cut : Set (Set R3 × Set R3))
    (place : Set R3 → R3 → R3) : Prop :=
  ∀ F G, UncutAdjacent P cut F G → ∀ x ∈ F ∩ G, place F x = place G x

/-- A net is an unfolding whose facets are placed rigidly, flatly and glued, with the relative
interiors of distinct placed facets disjoint. -/
def IsNet (P : Set R3) (cut : Set (Set R3 × Set R3))
    (place : Set R3 → R3 → R3) : Prop :=
  IsConvexPolyhedron P ∧ IsUnfoldingCut P cut ∧
    (∀ F, IsFacet P F → RigidPlacement F (place F)) ∧
      (∀ F, IsFacet P F → ∀ x ∈ F, (place F x).ofLp 2 = 0) ∧
        EdgesGlued P cut place ∧ Nonoverlapping P place

/-- A blooming keeps facets rigid, uncut edges glued, and the relative interiors of distinct
placed facets disjoint throughout the motion, so distinct points of the cut surface do not
collide except possibly on facet boundaries. -/
def HasBlooming (P : Set R3) (cut : Set (Set R3 × Set R3))
    (flat : Set R3 → R3 → R3) : Prop :=
  IsNet P cut flat ∧
    ∃ motion : ℝ → Set R3 → R3 → R3,
      (∀ F, IsFacet P F →
        ContinuousOn (fun p : ℝ × R3 => motion p.1 F p.2) (Set.Icc (0 : ℝ) 1 ×ˢ F)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          (∀ F, IsFacet P F → RigidPlacement F (motion t F)) ∧
            EdgesGlued P cut (motion t) ∧ Nonoverlapping P (motion t)) ∧
          (∀ F, IsFacet P F → ∀ x ∈ F, motion 0 F x = x) ∧
            ∀ F, IsFacet P F → ∀ x ∈ F, motion 1 F x = flat F x

/--
**The blooming question for nets of convex polyhedra.**

Does every net of every convex polyhedron admit a blooming?

As formalized here, the question is restricted to edge unfoldings: `IsUnfoldingCut` cuts only
along edges between adjacent facets. The general question allows cuts through the interior of
facets.
-/
@[category research open, question, AMS 52]
theorem blooming_nets_conjecture :
    ∀ (P : Set R3) (cut : Set (Set R3 × Set R3)) (flat : Set R3 → R3 → R3),
      IsNet P cut flat → HasBlooming P cut flat := by
  sorry

/-- The identity is an orientation-preserving rigid placement. -/
@[category test, AMS 52]
theorem rigidPlacement_id (F : Set R3) : RigidPlacement F id := by
  refine ⟨LinearIsometryEquiv.refl ℝ R3, 0, ?_, fun _ _ => by simp⟩
  simp

/-- A singleton is not a convex polyhedron. -/
@[category test, AMS 52]
theorem singleton_not_polyhedron (x : R3) : ¬ IsConvexPolyhedron ({x} : Set R3) := by
  intro h
  rcases h with ⟨s, hs, hinterior⟩
  exact hinterior.ne_empty (interior_singleton x)

/-- The four vertices of a regular tetrahedron. -/
noncomputable def tetraVertex : Fin 4 → R3
  | 0 => EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1
  | 1 => EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1
  | 2 => -EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1
  | 3 => -EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1

/-- The regular tetrahedron. -/
noncomputable def tetrahedron : Set R3 :=
  convexHull ℝ (Set.range tetraVertex)

/-- The tetrahedron is a convex polyhedron. -/
@[category test, AMS 52]
theorem tetrahedron_isConvexPolyhedron : IsConvexPolyhedron tetrahedron := by
  refine ⟨Finset.univ.image tetraVertex, ?_, ?_⟩
  · ext x; simp [tetrahedron]
  · -- The centroid lies in the interior because the vertices are affinely independent.
    let c : R3 := (1 / 4 : ℝ) • ∑ i : Fin 4, tetraVertex i
    have hc : c ∈ interior tetrahedron := by
      have hsum : ∑ i : Fin 4, tetraVertex i = 0 := by
        ext j
        fin_cases j <;> simp [tetraVertex, Fin.sum_univ_four]
      have hc0 : c = 0 := by simp [c, hsum]
      -- A small ball around the origin lies in the tetrahedron.
      refine mem_interior.2 ⟨Metric.ball c (1 / 4), ?_, Metric.isOpen_ball,
        Metric.mem_ball_self (by norm_num)⟩
      intro x hx
      have hcoord : ∀ i : Fin 3, |x.ofLp i| < 1 / 4 := by
        intro i
        have hle : |x.ofLp i| ≤ ‖x‖ := by
          have := PiLp.norm_apply_le x i
          simpa [Real.norm_eq_abs] using this
        have hx' : ‖x‖ < 1 / 4 := by
          simpa [hc0, dist_eq_norm] using hx
        exact lt_of_le_of_lt hle hx'
      -- Barycentric coordinates of a point near the origin are positive.
      let w : Fin 4 → ℝ := fun
        | 0 => (1 + x.ofLp 0 + x.ofLp 1 + x.ofLp 2) / 4
        | 1 => (1 + x.ofLp 0 - x.ofLp 1 - x.ofLp 2) / 4
        | 2 => (1 - x.ofLp 0 + x.ofLp 1 - x.ofLp 2) / 4
        | 3 => (1 - x.ofLp 0 - x.ofLp 1 + x.ofLp 2) / 4
      have hwpos : ∀ i, 0 < w i := by
        intro i
        have h0 := hcoord 0
        have h1 := hcoord 1
        have h2 := hcoord 2
        fin_cases i <;> simp [w] <;> linarith [abs_lt.mp h0, abs_lt.mp h1, abs_lt.mp h2]
      have hwsum : ∑ i : Fin 4, w i = 1 := by
        simp [w, Fin.sum_univ_four]
        ring
      have hxcomb : x = ∑ i : Fin 4, w i • tetraVertex i := by
        ext j
        fin_cases j <;> simp [w, tetraVertex, Fin.sum_univ_four] <;> ring
      rw [tetrahedron, hxcomb]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ => (hwpos i).le) hwsum
        (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
    exact ⟨c, hc⟩

/-- Nonoverlapping is symmetric in the two facets. -/
@[category test, AMS 52]
theorem nonoverlapping_symm {P : Set R3} {place : Set R3 → R3 → R3}
    (h : Nonoverlapping P place) {F G : Set R3}
    (hF : IsFacet P F) (hG : IsFacet P G) (hne : F ≠ G) :
    Disjoint (place G '' intrinsicInterior ℝ G) (place F '' intrinsicInterior ℝ F) :=
  (h F G hF hG hne).symm

end BloomingNetsConjecture
