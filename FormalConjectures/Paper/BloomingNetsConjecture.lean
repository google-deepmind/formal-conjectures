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

A net of a convex polyhedron is obtained by cutting the surface so that the uncut dual edges form
a spanning tree of the facets, then unfolding the cut surface into a nonoverlapping planar polygon
with uncut edges kept glued. A blooming is a continuous motion of that cut surface, with every
face kept rigid and uncut edges kept glued, from the polyhedron to a flat nonoverlapping placement
of the net. Demaine, Demaine, Hart, Iacono, Langerman, and O'Rourke proved in 2009 that every
convex polyhedron has some net that blooms. It remains unknown whether every net of every convex
polyhedron has a blooming. The 2026 result on prismatoids treats only that special class.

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

/-- Distinct placed facets are noncrossing: a plane separates them into opposite closed halfspaces. -/
def Nonoverlapping (P : Set R3) (place : Set R3 → R3 → R3) : Prop :=
  ∀ F G, IsFacet P F → IsFacet P G → F ≠ G →
    ∃ (a : R3) (c : ℝ), a ≠ 0 ∧
      (((∀ x ∈ place F '' F, inner ℝ a x ≤ c) ∧ ∀ x ∈ place G '' G, c ≤ inner ℝ a x) ∨
        ((∀ x ∈ place F '' F, c ≤ inner ℝ a x) ∧ ∀ x ∈ place G '' G, inner ℝ a x ≤ c))

/-- Uncut edges stay glued. -/
def EdgesGlued (P : Set R3) (cut : Set (Set R3 × Set R3))
    (place : Set R3 → R3 → R3) : Prop :=
  ∀ F G, UncutAdjacent P cut F G → ∀ x ∈ F ∩ G, place F x = place G x

/-- A net is an unfolding whose facets are placed rigidly, flatly, glued, and without crossing. -/
def IsNet (P : Set R3) (cut : Set (Set R3 × Set R3))
    (place : Set R3 → R3 → R3) : Prop :=
  IsConvexPolyhedron P ∧ IsUnfoldingCut P cut ∧
    (∀ F, IsFacet P F → RigidPlacement F (place F)) ∧
      (∀ F, IsFacet P F → ∀ x ∈ F, (place F x).ofLp 2 = 0) ∧
        EdgesGlued P cut place ∧ Nonoverlapping P place

/-- A blooming keeps facets rigid, uncut edges glued, and placed facets noncrossing. -/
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

/-- A coordinate vector in `ℝ³`. -/
noncomputable def coord (x y z : ℝ) : R3 :=
  EuclideanSpace.single 0 x + EuclideanSpace.single 1 y + EuclideanSpace.single 2 z

/-- The eight vertices of the cube `[-1, 1]³`. -/
noncomputable def cubeVertex (s : Fin 3 → Bool) : R3 :=
  coord (if s 0 then 1 else -1) (if s 1 then 1 else -1) (if s 2 then 1 else -1)

/-- The cube `[-1, 1]³`, as the convex hull of its vertices. -/
noncomputable def cube : Set R3 :=
  convexHull ℝ (Set.range cubeVertex)

/-- The axis and outward sign of a cube face. Index `0` is the bottom face. -/
def cubeFaceAxis : Fin 6 → Fin 3
  | 0 => 2
  | 1 => 2
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 0

/-- The outward sign of a cube face. -/
def cubeFaceSign : Fin 6 → ℝ
  | 0 => -1
  | 1 => 1
  | 2 => -1
  | 3 => 1
  | 4 => -1
  | 5 => 1

/-- The six faces of the cube. -/
noncomputable def cubeFace (i : Fin 6) : Set R3 :=
  cube ∩ {x | x.ofLp (cubeFaceAxis i) = cubeFaceSign i}

/-- Uncut dual edges of a spanning tree of the cube faces. -/
def cubeTreeEdge (i j : Fin 6) : Prop :=
  (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
    (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
      (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
        (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) ∨
          (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)

/-- Two cube faces share an edge exactly when they use different axes. -/
def cubeFacesAdjacent (i j : Fin 6) : Prop :=
  cubeFaceAxis i ≠ cubeFaceAxis j

/-- The cut that leaves a spanning tree of the cube dual graph. -/
def cubeCut : Set (Set R3 × Set R3) :=
  {e | ∃ i j : Fin 6, e = (cubeFace i, cubeFace j) ∧
    cubeFacesAdjacent i j ∧ ¬ cubeTreeEdge i j}

/-- A flat cross placement of the cube faces. -/
noncomputable def cubePlace (F : Set R3) (x : R3) : R3 :=
  if F = cubeFace 0 then coord (x.ofLp 0) (x.ofLp 1) 0
  else if F = cubeFace 1 then coord (x.ofLp 0) (4 - x.ofLp 1) 0
  else if F = cubeFace 2 then coord (x.ofLp 0) (-x.ofLp 2 - 2) 0
  else if F = cubeFace 3 then coord (x.ofLp 0) (x.ofLp 2 + 2) 0
  else if F = cubeFace 4 then coord (-x.ofLp 2 - 2) (x.ofLp 1) 0
  else if F = cubeFace 5 then coord (x.ofLp 2 + 2) (x.ofLp 1) 0
  else coord (x.ofLp 0) (x.ofLp 1) 0

/-- Coordinates of a vector assembled from three scalars. -/
@[category test, AMS 52]
lemma coord_ofLp (x y z : ℝ) (i : Fin 3) :
    (coord x y z).ofLp i = if i = 0 then x else if i = 1 then y else z := by
  fin_cases i <;> simp [coord]

/-- The inner product is the sum of coordinate products. -/
@[category test, AMS 52]
lemma inner_coord_sum (a x : R3) :
    inner ℝ a x = a.ofLp 0 * x.ofLp 0 + a.ofLp 1 * x.ofLp 1 + a.ofLp 2 * x.ofLp 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- Every cube point lies in `[-1, 1]³`. -/
@[category test, AMS 52]
lemma cube_coord_bound {x : R3} (hx : x ∈ cube) (i : Fin 3) : |x.ofLp i| ≤ 1 := by
  have hconv : Convex ℝ {y : R3 | |y.ofLp i| ≤ 1} := by
    intro y hy z hz a b ha hb hab
    have hy' : |y.ofLp i| ≤ 1 := hy
    have hz' : |z.ofLp i| ≤ 1 := hz
    have hcoord : |(a • y + b • z).ofLp i| ≤ a * |y.ofLp i| + b * |z.ofLp i| := by
      calc
        |(a • y + b • z).ofLp i| = |a * y.ofLp i + b * z.ofLp i| := by simp
        _ ≤ |a * y.ofLp i| + |b * z.ofLp i| := abs_add_le _ _
        _ = a * |y.ofLp i| + b * |z.ofLp i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc
      |(a • y + b • z).ofLp i| ≤ a * |y.ofLp i| + b * |z.ofLp i| := hcoord
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  have hverts : Set.range cubeVertex ⊆ {y : R3 | |y.ofLp i| ≤ 1} := by
    intro y hy
    rcases hy with ⟨s, rfl⟩
    fin_cases i <;> simp [cubeVertex, coord_ofLp] <;> split_ifs <;> norm_num
  exact convexHull_min hverts hconv hx

/-- A point with coordinates in `[-1, 1]` lies in the cube. -/
@[category test, AMS 52]
lemma cube_mem_of_bound {x : R3} (hbound : ∀ i : Fin 3, |x.ofLp i| ≤ 1) : x ∈ cube := by
  let w : (Fin 3 → Bool) → ℝ := fun s =>
    ∏ i : Fin 3, if s i then (1 + x.ofLp i) / 2 else (1 - x.ofLp i) / 2
  have hw : ∀ s, 0 ≤ w s := by
    intro s
    refine Finset.prod_nonneg ?_
    intro i _
    have hi := abs_le.mp (hbound i)
    split_ifs <;> linarith
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun s => (s 0, s 1, s 2)
      invFun := fun p i => if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
      left_inv := by intro s; ext i; fin_cases i <;> simp
      right_inv := by intro p; simp }
  have hwsum : ∑ s : Fin 3 → Bool, w s = 1 := by
    rw [← e.symm.sum_comp]
    simp [e, w, Fin.prod_univ_three, Fintype.sum_prod_type]
    ring
  have hxcomb : x = ∑ s : Fin 3 → Bool, w s • cubeVertex s := by
    ext i
    rw [← e.symm.sum_comp]
    fin_cases i <;> simp [e, w, cubeVertex, coord_ofLp, Fin.prod_univ_three,
      Fintype.sum_prod_type] <;> ring
  rw [cube, hxcomb]
  exact (convex_convexHull ℝ _).sum_mem (fun s _ => hw s) hwsum
    (fun s _ => subset_convexHull ℝ _ (Set.mem_range_self s))

/-- The cube is a convex polyhedron. -/
@[category test, AMS 52]
lemma cube_isConvexPolyhedron : IsConvexPolyhedron cube := by
  refine ⟨Finset.univ.image cubeVertex, ?_, ?_⟩
  · ext x; simp [cube]
  · refine ⟨0, ?_⟩
    refine mem_interior.2 ⟨Metric.ball (0 : R3) (1 / 2), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
    intro x hx
    have hbound : ∀ i : Fin 3, |x.ofLp i| ≤ 1 := by
      intro i
      have hle : |x.ofLp i| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      have : ‖x‖ < 1 / 2 := by simpa [dist_eq_norm] using hx
      linarith
    exact cube_mem_of_bound hbound

/-- Coordinate formula for a standard basis vector. -/
@[category test, AMS 52]
lemma single_ofLp (j i : Fin 3) (c : ℝ) :
    (EuclideanSpace.single j c : R3).ofLp i = if i = j then c else 0 := by
  simp [PiLp.single_apply]

/-- A vertex of the cube lies on the face selected by its sign. -/
@[category test, AMS 52]
lemma cubeVertex_mem_face (i : Fin 6) (s : Fin 3 → Bool)
    (hs : (if s (cubeFaceAxis i) then (1 : ℝ) else -1) = cubeFaceSign i) :
    cubeVertex s ∈ cubeFace i := by
  refine ⟨subset_convexHull ℝ _ (Set.mem_range_self s), ?_⟩
  change (cubeVertex s).ofLp (cubeFaceAxis i) = cubeFaceSign i
  have hcoord : (cubeVertex s).ofLp (cubeFaceAxis i) =
      if s (cubeFaceAxis i) then (1 : ℝ) else -1 := by
    fin_cases i <;> simp [cubeVertex, coord_ofLp, cubeFaceAxis] <;> rfl
  rw [hcoord, hs]

/-- The supporting functional of a cube face. -/
@[category test, AMS 52]
lemma cubeFace_inner (i : Fin 6) (x : R3) :
    inner ℝ (cubeFaceSign i • EuclideanSpace.single (cubeFaceAxis i) 1) x =
      cubeFaceSign i * x.ofLp (cubeFaceAxis i) := by
  fin_cases i <;> simp [cubeFaceAxis, cubeFaceSign, inner_coord_sum]

/-- Each cube face is a facet. -/
@[category test, AMS 52]
lemma cubeFace_isFacet (i : Fin 6) : IsFacet cube (cubeFace i) := by
  let a : R3 := cubeFaceSign i • EuclideanSpace.single (cubeFaceAxis i) 1
  have ha : a ≠ 0 := by
    intro h
    have hcoord : a.ofLp (cubeFaceAxis i) = cubeFaceSign i := by
      simp [a]
    have : cubeFaceSign i = 0 := by simp [h] at hcoord; exact hcoord.symm
    fin_cases i <;> simp [cubeFaceSign] at this
  have hsupport : ∀ x ∈ cube, inner ℝ a x ≤ 1 := by
    intro x hx
    have hb := abs_le.mp (cube_coord_bound hx (cubeFaceAxis i))
    rw [cubeFace_inner]
    fin_cases i <;> simp [cubeFaceSign, cubeFaceAxis] at hb ⊢ <;> linarith
  have hface : cubeFace i = cube ∩ {x | inner ℝ a x = 1} := by
    ext x
    constructor
    · intro hx
      refine ⟨hx.1, ?_⟩
      change inner ℝ a x = 1
      rw [cubeFace_inner, hx.2]
      fin_cases i <;> simp [cubeFaceSign]
    · intro hx
      refine ⟨hx.1, ?_⟩
      have hinner : inner ℝ a x = 1 := hx.2
      rw [cubeFace_inner] at hinner
      fin_cases i <;> simp [cubeFaceSign, cubeFaceAxis] at hinner ⊢ <;> linarith
  have hnonempty : (cubeFace i).Nonempty := by
    refine ⟨cubeVertex (fun k => decide (cubeFaceSign i = 1 ∨ k ≠ cubeFaceAxis i)), ?_⟩
    apply cubeVertex_mem_face
    fin_cases i <;> simp [cubeFaceAxis, cubeFaceSign] <;> norm_num
  refine ⟨⟨hnonempty, Set.inter_subset_left, a, 1, ha, hsupport, hface⟩, ?_⟩
  -- Three vertices of the face are noncollinear.
  let p := cubeVertex fun k => decide (k = cubeFaceAxis i ∧ cubeFaceSign i = 1)
  let q := cubeVertex fun k =>
    decide ((k = cubeFaceAxis i ∧ cubeFaceSign i = 1) ∨
      (k ≠ cubeFaceAxis i ∧ k = if cubeFaceAxis i = 0 then 1 else 0))
  let r := cubeVertex fun k =>
    decide ((k = cubeFaceAxis i ∧ cubeFaceSign i = 1) ∨
      (k ≠ cubeFaceAxis i ∧ k = if cubeFaceAxis i = 2 then 1 else 2))
  have hp : p ∈ cubeFace i := by
    apply cubeVertex_mem_face
    fin_cases i <;> simp [cubeFaceAxis, cubeFaceSign] <;> norm_num
  have hq : q ∈ cubeFace i := by
    apply cubeVertex_mem_face
    fin_cases i <;> simp [cubeFaceAxis, cubeFaceSign] <;> norm_num
  have hr : r ∈ cubeFace i := by
    apply cubeVertex_mem_face
    fin_cases i <;> simp [cubeFaceAxis, cubeFaceSign] <;> norm_num
  refine ⟨p, q, r, hp, hq, hr, ?_⟩
  intro hcol
  have hrank : Module.finrank ℝ (vectorSpan ℝ ({p, q, r} : Set R3)) ≤ 1 :=
    (collinear_iff_finrank_le_one (k := ℝ)).1 hcol
  have hdiff : LinearIndependent ℝ ![q - p, r - p] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hcoord : ∀ j : Fin 3, s * (q - p).ofLp j + t * (r - p).ofLp j = 0 := by
      intro j
      simpa using congrArg (fun v : R3 => v.ofLp j) hst
    fin_cases i
    · have h1 := hcoord 0
      have h2 := hcoord 1
      simp [p, q, r, cubeVertex, coord_ofLp, cubeFaceAxis] at h1 h2
      constructor <;> linarith
    · have h1 := hcoord 0
      have h2 := hcoord 1
      simp [p, q, r, cubeVertex, coord_ofLp, cubeFaceAxis] at h1 h2
      constructor <;> linarith
    · have h1 := hcoord 0
      have h2 := hcoord 2
      simp [p, q, r, cubeVertex, coord_ofLp, cubeFaceAxis] at h1 h2
      constructor <;> linarith
    · have h1 := hcoord 0
      have h2 := hcoord 2
      simp [p, q, r, cubeVertex, coord_ofLp, cubeFaceAxis] at h1 h2
      constructor <;> linarith
    · have h1 := hcoord 1
      have h2 := hcoord 2
      simp [p, q, r, cubeVertex, coord_ofLp, cubeFaceAxis] at h1 h2
      constructor <;> linarith
    · have h1 := hcoord 1
      have h2 := hcoord 2
      simp [p, q, r, cubeVertex, coord_ofLp, cubeFaceAxis] at h1 h2
      constructor <;> linarith
  have hspan : 2 ≤ Module.finrank ℝ (vectorSpan ℝ ({p, q, r} : Set R3)) := by
    have hsub : Submodule.span ℝ (Set.range ![q - p, r - p]) ≤
        vectorSpan ℝ ({p, q, r} : Set R3) := by
      rw [Submodule.span_le]
      intro v hv
      rcases hv with ⟨j, rfl⟩
      fin_cases j
      · exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
      · exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
    have := finrank_span_eq_card hdiff
    have hcard : Fintype.card (Fin 2) = 2 := by simp
    calc
      2 = Module.finrank ℝ (Submodule.span ℝ (Set.range ![q - p, r - p])) := by
        rw [← hcard, ← this]
      _ ≤ Module.finrank ℝ (vectorSpan ℝ ({p, q, r} : Set R3)) :=
        Submodule.finrank_mono hsub
  linarith

/-- A linear functional on the cube is at most the sum of the absolute values of its coefficients. -/
@[category test, AMS 52]
lemma cube_inner_le (a x : R3) (hx : x ∈ cube) :
    inner ℝ a x ≤ |a.ofLp 0| + |a.ofLp 1| + |a.ofLp 2| := by
  rw [inner_coord_sum]
  have hle : ∀ i : Fin 3, a.ofLp i * x.ofLp i ≤ |a.ofLp i| := by
    intro i
    calc
      a.ofLp i * x.ofLp i ≤ |a.ofLp i * x.ofLp i| := le_abs_self _
      _ = |a.ofLp i| * |x.ofLp i| := abs_mul _ _
      _ ≤ |a.ofLp i| * 1 := by gcongr; exact cube_coord_bound hx i
      _ = |a.ofLp i| := mul_one _
  linarith [hle 0, hle 1, hle 2]

/-- The sign vertex attains the maximum of a linear functional on the cube. -/
@[category test, AMS 52]
lemma cube_inner_signVertex (a : R3) :
    inner ℝ a (cubeVertex fun i => decide (0 ≤ a.ofLp i)) =
      |a.ofLp 0| + |a.ofLp 1| + |a.ofLp 2| := by
  rw [inner_coord_sum]
  have h : ∀ i : Fin 3,
      a.ofLp i * (cubeVertex fun j => decide (0 ≤ a.ofLp j)).ofLp i = |a.ofLp i| := by
    intro i
    have hv : (cubeVertex fun j => decide (0 ≤ a.ofLp j)).ofLp i =
        if 0 ≤ a.ofLp i then (1 : ℝ) else -1 := by
      fin_cases i <;> simp [cubeVertex, coord_ofLp]
    rw [hv]
    split_ifs with hi
    · simp [abs_of_nonneg hi]
    · have : a.ofLp i < 0 := lt_of_not_ge hi
      simp [abs_of_neg this]
  linarith [h 0, h 1, h 2]

/-- Every facet of the cube is one of the six faces. -/
@[category test, AMS 52]
lemma cube_facet_eq_face {F : Set R3} (hF : IsFacet cube F) : ∃ i : Fin 6, F = cubeFace i := by
  rcases hF with ⟨⟨_, _, a, c, ha, hsupport, hface⟩, x, y, z, hx, hy, hz, hncol⟩
  let m := |a.ofLp 0| + |a.ofLp 1| + |a.ofLp 2|
  have hm : c = m := by
    have hle : ∀ p ∈ cube, inner ℝ a p ≤ m := fun p hp => cube_inner_le a p hp
    have hxv : cubeVertex (fun i => decide (0 ≤ a.ofLp i)) ∈ cube :=
      subset_convexHull ℝ _ (Set.mem_range_self _)
    have hmax : inner ℝ a (cubeVertex fun i => decide (0 ≤ a.ofLp i)) = m :=
      cube_inner_signVertex a
    have hxF : x ∈ F := hx
    rw [hface] at hxF
    have hxc : inner ℝ a x = c := hxF.2
    have : c ≤ m := by
      have := hle x hxF.1
      linarith
    have : m ≤ c := by
      have := hsupport _ hxv
      linarith
    linarith
  have hfixed : ∀ p ∈ F, ∀ i : Fin 3, a.ofLp i ≠ 0 →
      p.ofLp i = if 0 ≤ a.ofLp i then (1 : ℝ) else -1 := by
    intro p hp i hi
    have hpface : p ∈ cube ∩ {q | inner ℝ a q = c} := by rwa [← hface]
    have hbound := cube_coord_bound hpface.1
    have heq : inner ℝ a p = m := by rw [← hm]; exact hpface.2
    -- Equality forces each nonzero coefficient to meet the corresponding face.
    have hsum : a.ofLp 0 * p.ofLp 0 + a.ofLp 1 * p.ofLp 1 + a.ofLp 2 * p.ofLp 2 = m := by
      rw [← inner_coord_sum]; exact heq
    have hterm : ∀ j : Fin 3, a.ofLp j * p.ofLp j ≤ |a.ofLp j| := by
      intro j
      calc
        a.ofLp j * p.ofLp j ≤ |a.ofLp j| * |p.ofLp j| := by
          rw [← abs_mul]; exact le_abs_self _
        _ ≤ |a.ofLp j| * 1 := by gcongr; exact hbound j
        _ = |a.ofLp j| := mul_one _
    have hm' : m = |a.ofLp 0| + |a.ofLp 1| + |a.ofLp 2| := rfl
    have hall0 : a.ofLp 0 * p.ofLp 0 = |a.ofLp 0| := by linarith [hterm 0, hterm 1, hterm 2]
    have hall1 : a.ofLp 1 * p.ofLp 1 = |a.ofLp 1| := by linarith [hterm 0, hterm 1, hterm 2]
    have hall2 : a.ofLp 2 * p.ofLp 2 = |a.ofLp 2| := by linarith [hterm 0, hterm 1, hterm 2]
    have hprod : a.ofLp i * p.ofLp i = |a.ofLp i| := by
      fin_cases i
      · exact hall0
      · exact hall1
      · exact hall2
    by_cases hpos : 0 ≤ a.ofLp i
    · have hmul : a.ofLp i * p.ofLp i = a.ofLp i := by
        simpa [abs_of_nonneg hpos] using hprod
      have hp1 : p.ofLp i = 1 := by
        have hzero : a.ofLp i * (p.ofLp i - 1) = 0 := by linarith
        have := (mul_eq_zero.mp hzero).resolve_left hi
        linarith
      simp [hpos, hp1]
    · have hneg : a.ofLp i < 0 := lt_of_not_ge hpos
      have hmul : a.ofLp i * p.ofLp i = -a.ofLp i := by
        simpa [abs_of_neg hneg] using hprod
      have hp1 : p.ofLp i = -1 := by
        have hzero : a.ofLp i * (p.ofLp i + 1) = 0 := by linarith
        have := (mul_eq_zero.mp hzero).resolve_left hi
        linarith
      simp [hpos, hp1]
  -- A nonzero supporting normal of a facet has exactly one nonzero coordinate.
  have hone : (a.ofLp 0 ≠ 0 ∧ a.ofLp 1 = 0 ∧ a.ofLp 2 = 0) ∨
      (a.ofLp 1 ≠ 0 ∧ a.ofLp 0 = 0 ∧ a.ofLp 2 = 0) ∨
        (a.ofLp 2 ≠ 0 ∧ a.ofLp 0 = 0 ∧ a.ofLp 1 = 0) := by
    by_contra hnone
    have htwo : (a.ofLp 0 ≠ 0 ∧ a.ofLp 1 ≠ 0) ∨ (a.ofLp 0 ≠ 0 ∧ a.ofLp 2 ≠ 0) ∨
        (a.ofLp 1 ≠ 0 ∧ a.ofLp 2 ≠ 0) ∨ (a.ofLp 0 = 0 ∧ a.ofLp 1 = 0 ∧ a.ofLp 2 = 0) := by
      by_cases h0 : a.ofLp 0 = 0 <;> by_cases h1 : a.ofLp 1 = 0 <;> by_cases h2 : a.ofLp 2 = 0 <;>
        simp_all
    rcases htwo with h01 | h02 | h12 | hzero
    · have hx0 := hfixed x hx 0 h01.1
      have hy0 := hfixed y hy 0 h01.1
      have hz0 := hfixed z hz 0 h01.1
      have hx1 := hfixed x hx 1 h01.2
      have hy1 := hfixed y hy 1 h01.2
      have hz1 := hfixed z hz 1 h01.2
      have hspan : vectorSpan ℝ ({x, y, z} : Set R3) ≤
          Submodule.span ℝ ({EuclideanSpace.single 2 1} : Set R3) := by
        rw [vectorSpan_eq_span_vsub_set_right ℝ (show x ∈ ({x, y, z} : Set R3) by simp)]
        refine Submodule.span_le.2 ?_
        intro d hd
        rcases hd with ⟨p, hp, rfl⟩
        have hpF : p ∈ F := by
          simp at hp
          rcases hp with rfl | rfl | rfl <;> assumption
        have hp0 := hfixed p hpF 0 h01.1
        have hp1 := hfixed p hpF 1 h01.2
        have : p - x = (p.ofLp 2 - x.ofLp 2) • EuclideanSpace.single 2 (1 : ℝ) := by
          ext j
          fin_cases j <;> simp [hp0, hx0, hp1, hx1]
        change p -ᵥ x ∈ _
        rw [vsub_eq_sub, this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      have hrank : Module.finrank ℝ (vectorSpan ℝ ({x, y, z} : Set R3)) ≤ 1 := by
        have := Submodule.finrank_mono hspan
        have hle : Module.finrank ℝ (Submodule.span ℝ ({EuclideanSpace.single 2 1} : Set R3)) ≤ 1 :=
          finrank_span_le_card (R := ℝ) _
        exact this.trans (by simpa using hle)
      exact hncol ((collinear_iff_finrank_le_one (k := ℝ)).2 hrank)
    · have hspan : vectorSpan ℝ ({x, y, z} : Set R3) ≤
          Submodule.span ℝ ({EuclideanSpace.single 1 1} : Set R3) := by
        rw [vectorSpan_eq_span_vsub_set_right ℝ (show x ∈ ({x, y, z} : Set R3) by simp)]
        refine Submodule.span_le.2 ?_
        intro d hd
        rcases hd with ⟨p, hp, rfl⟩
        have hpF : p ∈ F := by
          simp at hp
          rcases hp with rfl | rfl | rfl <;> assumption
        have hp0 := hfixed p hpF 0 h02.1
        have hx0 := hfixed x hx 0 h02.1
        have hp2 := hfixed p hpF 2 h02.2
        have hx2 := hfixed x hx 2 h02.2
        have : p - x = (p.ofLp 1 - x.ofLp 1) • EuclideanSpace.single 1 (1 : ℝ) := by
          ext j
          fin_cases j <;> simp [hp0, hx0, hp2, hx2]
        change p -ᵥ x ∈ _
        rw [vsub_eq_sub, this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      have hrank : Module.finrank ℝ (vectorSpan ℝ ({x, y, z} : Set R3)) ≤ 1 := by
        have := Submodule.finrank_mono hspan
        have hle : Module.finrank ℝ (Submodule.span ℝ ({EuclideanSpace.single 1 1} : Set R3)) ≤ 1 :=
          finrank_span_le_card (R := ℝ) _
        exact this.trans (by simpa using hle)
      exact hncol ((collinear_iff_finrank_le_one (k := ℝ)).2 hrank)
    · have hspan : vectorSpan ℝ ({x, y, z} : Set R3) ≤
          Submodule.span ℝ ({EuclideanSpace.single 0 1} : Set R3) := by
        rw [vectorSpan_eq_span_vsub_set_right ℝ (show x ∈ ({x, y, z} : Set R3) by simp)]
        refine Submodule.span_le.2 ?_
        intro d hd
        rcases hd with ⟨p, hp, rfl⟩
        have hpF : p ∈ F := by
          simp at hp
          rcases hp with rfl | rfl | rfl <;> assumption
        have hp1 := hfixed p hpF 1 h12.1
        have hx1 := hfixed x hx 1 h12.1
        have hp2 := hfixed p hpF 2 h12.2
        have hx2 := hfixed x hx 2 h12.2
        have : p - x = (p.ofLp 0 - x.ofLp 0) • EuclideanSpace.single 0 (1 : ℝ) := by
          ext j
          fin_cases j <;> simp [hp1, hx1, hp2, hx2]
        change p -ᵥ x ∈ _
        rw [vsub_eq_sub, this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      have hrank : Module.finrank ℝ (vectorSpan ℝ ({x, y, z} : Set R3)) ≤ 1 := by
        have := Submodule.finrank_mono hspan
        have hle : Module.finrank ℝ (Submodule.span ℝ ({EuclideanSpace.single 0 1} : Set R3)) ≤ 1 :=
          finrank_span_le_card (R := ℝ) _
        exact this.trans (by simpa using hle)
      exact hncol ((collinear_iff_finrank_le_one (k := ℝ)).2 hrank)
    · exact ha (by ext i; fin_cases i <;> simp [hzero])
  -- Identify the face from the unique nonzero coordinate.
  rcases hone with h0 | h1 | h2
  · by_cases hpos : 0 ≤ a.ofLp 0
    · refine ⟨5, ?_⟩
      ext p
      constructor
      · intro hp
        have hp0 := hfixed p hp 0 h0.1
        simp [hpos] at hp0
        exact ⟨by rw [hface] at hp; exact hp.1, by simp [cubeFaceAxis, cubeFaceSign, hp0]⟩
      · intro hp
        have hp0 : p.ofLp 0 = 1 := by simpa [cubeFace, cubeFaceAxis, cubeFaceSign] using hp.2
        have hinner : inner ℝ a p = m := by
          rw [inner_coord_sum, h0.2.1, h0.2.2, hp0]
          simp [m, abs_of_nonneg hpos, h0.2.1, h0.2.2]
        rw [hface]
        exact ⟨hp.1, by simp [hm, hinner]⟩
    · refine ⟨4, ?_⟩
      ext p
      constructor
      · intro hp
        have hp0 := hfixed p hp 0 h0.1
        simp [hpos] at hp0
        exact ⟨by rw [hface] at hp; exact hp.1, by simp [cubeFaceAxis, cubeFaceSign, hp0]⟩
      · intro hp
        have hp0 : p.ofLp 0 = -1 := by simpa [cubeFace, cubeFaceAxis, cubeFaceSign] using hp.2
        have hneg : a.ofLp 0 < 0 := lt_of_not_ge hpos
        have hinner : inner ℝ a p = m := by
          rw [inner_coord_sum, h0.2.1, h0.2.2, hp0]
          simp [m, abs_of_neg hneg, h0.2.1, h0.2.2]
        rw [hface]
        exact ⟨hp.1, by simp [hm, hinner]⟩
  · by_cases hpos : 0 ≤ a.ofLp 1
    · refine ⟨3, ?_⟩
      ext p
      constructor
      · intro hp
        have hp1 := hfixed p hp 1 h1.1
        simp [hpos] at hp1
        exact ⟨by rw [hface] at hp; exact hp.1, by simp [cubeFaceAxis, cubeFaceSign, hp1]⟩
      · intro hp
        have hp1 : p.ofLp 1 = 1 := by simpa [cubeFace, cubeFaceAxis, cubeFaceSign] using hp.2
        have hinner : inner ℝ a p = m := by
          rw [inner_coord_sum, h1.2.1, h1.2.2, hp1]
          simp [m, abs_of_nonneg hpos, h1.2.1, h1.2.2]
        rw [hface]
        exact ⟨hp.1, by simp [hm, hinner]⟩
    · refine ⟨2, ?_⟩
      ext p
      constructor
      · intro hp
        have hp1 := hfixed p hp 1 h1.1
        simp [hpos] at hp1
        exact ⟨by rw [hface] at hp; exact hp.1, by simp [cubeFaceAxis, cubeFaceSign, hp1]⟩
      · intro hp
        have hp1 : p.ofLp 1 = -1 := by simpa [cubeFace, cubeFaceAxis, cubeFaceSign] using hp.2
        have hneg : a.ofLp 1 < 0 := lt_of_not_ge hpos
        have hinner : inner ℝ a p = m := by
          rw [inner_coord_sum, h1.2.1, h1.2.2, hp1]
          simp [m, abs_of_neg hneg, h1.2.1, h1.2.2]
        rw [hface]
        exact ⟨hp.1, by simp [hm, hinner]⟩
  · by_cases hpos : 0 ≤ a.ofLp 2
    · refine ⟨1, ?_⟩
      ext p
      constructor
      · intro hp
        have hp2 := hfixed p hp 2 h2.1
        simp [hpos] at hp2
        exact ⟨by rw [hface] at hp; exact hp.1, by simp [cubeFaceAxis, cubeFaceSign, hp2]⟩
      · intro hp
        have hp2 : p.ofLp 2 = 1 := by simpa [cubeFace, cubeFaceAxis, cubeFaceSign] using hp.2
        have hinner : inner ℝ a p = m := by
          rw [inner_coord_sum, h2.2.1, h2.2.2, hp2]
          simp [m, abs_of_nonneg hpos, h2.2.1, h2.2.2]
        rw [hface]
        exact ⟨hp.1, by simp [hm, hinner]⟩
    · refine ⟨0, ?_⟩
      ext p
      constructor
      · intro hp
        have hp2 := hfixed p hp 2 h2.1
        simp [hpos] at hp2
        exact ⟨by rw [hface] at hp; exact hp.1, by simp [cubeFaceAxis, cubeFaceSign, hp2]⟩
      · intro hp
        have hp2 : p.ofLp 2 = -1 := by simpa [cubeFace, cubeFaceAxis, cubeFaceSign] using hp.2
        have hneg : a.ofLp 2 < 0 := lt_of_not_ge hpos
        have hinner : inner ℝ a p = m := by
          rw [inner_coord_sum, h2.2.1, h2.2.2, hp2]
          simp [m, abs_of_neg hneg, h2.2.1, h2.2.2]
        rw [hface]
        exact ⟨hp.1, by simp [hm, hinner]⟩

/-- The centre of a cube face. -/
noncomputable def cubeFaceCenter (i : Fin 6) : R3 :=
  coord (if cubeFaceAxis i = 0 then cubeFaceSign i else 0)
    (if cubeFaceAxis i = 1 then cubeFaceSign i else 0)
    (if cubeFaceAxis i = 2 then cubeFaceSign i else 0)

/-- The face centre lies on its face and on no other face. -/
@[category test, AMS 52]
lemma cubeFaceCenter_mem (i : Fin 6) : cubeFaceCenter i ∈ cubeFace i := by
  refine ⟨cube_mem_of_bound ?_, ?_⟩
  · intro k
    fin_cases i <;> fin_cases k <;> simp [cubeFaceCenter, cubeFaceAxis, cubeFaceSign, coord_ofLp]
  · fin_cases i <;> simp [cubeFaceCenter, cubeFaceAxis, cubeFaceSign, coord_ofLp]

/-- Distinct cube faces are unequal as sets. -/
@[category test, AMS 52]
lemma cubeFace_injective {i j : Fin 6} (h : cubeFace i = cubeFace j) : i = j := by
  by_contra hne
  have hi := cubeFaceCenter_mem i
  have hj : cubeFaceCenter i ∈ cubeFace j := by rwa [← h]
  have hci := hi.2
  have hcj := hj.2
  fin_cases i <;> fin_cases j <;>
    simp [cubeFaceCenter, cubeFaceAxis, cubeFaceSign, coord_ofLp] at hci hcj hne <;>
    norm_num at hcj

/-- A point on the edge shared by two adjacent faces. -/
noncomputable def cubeEdgePoint (i j : Fin 6) (free : ℝ) : R3 :=
  coord
    (if cubeFaceAxis i = 0 then cubeFaceSign i else if cubeFaceAxis j = 0 then cubeFaceSign j else free)
    (if cubeFaceAxis i = 1 then cubeFaceSign i else if cubeFaceAxis j = 1 then cubeFaceSign j else free)
    (if cubeFaceAxis i = 2 then cubeFaceSign i else if cubeFaceAxis j = 2 then cubeFaceSign j else free)

/-- Adjacent cube faces share two distinct points. -/
@[category test, AMS 52]
lemma cubeFace_adjacent {i j : Fin 6} (h : cubeFacesAdjacent i j) :
    AdjacentFacets (cubeFace i) (cubeFace j) := by
  refine ⟨fun heq => h (by rw [cubeFace_injective heq]), ?_⟩
  refine ⟨cubeEdgePoint i j 1, cubeEdgePoint i j (-1), ?_, ?_, ?_⟩
  · constructor
    · refine ⟨cube_mem_of_bound ?_, ?_⟩
      · intro k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [cubeEdgePoint, cubeFacesAdjacent, cubeFaceAxis, cubeFaceSign, coord_ofLp] at h ⊢
      · fin_cases i <;> fin_cases j <;>
          simp [cubeEdgePoint, cubeFacesAdjacent, cubeFaceAxis, cubeFaceSign, coord_ofLp] at h ⊢
    · refine ⟨cube_mem_of_bound ?_, ?_⟩
      · intro k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [cubeEdgePoint, cubeFacesAdjacent, cubeFaceAxis, cubeFaceSign, coord_ofLp] at h ⊢
      · fin_cases i <;> fin_cases j <;>
          simp [cubeEdgePoint, cubeFacesAdjacent, cubeFaceAxis, cubeFaceSign, coord_ofLp] at h ⊢
  · constructor
    · refine ⟨cube_mem_of_bound ?_, ?_⟩
      · intro k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [cubeEdgePoint, cubeFacesAdjacent, cubeFaceAxis, cubeFaceSign, coord_ofLp] at h ⊢
      · fin_cases i <;> fin_cases j <;>
          simp [cubeEdgePoint, cubeFacesAdjacent, cubeFaceAxis, cubeFaceSign, coord_ofLp] at h ⊢
    · refine ⟨cube_mem_of_bound ?_, ?_⟩
      · intro k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [cubeEdgePoint, cubeFacesAdjacent, cubeFaceAxis, cubeFaceSign, coord_ofLp] at h ⊢
      · fin_cases i <;> fin_cases j <;>
          simp [cubeEdgePoint, cubeFacesAdjacent, cubeFaceAxis, cubeFaceSign, coord_ofLp] at h ⊢
  · intro heq
    let free : Fin 3 :=
      if cubeFaceAxis i ≠ 0 ∧ cubeFaceAxis j ≠ 0 then 0
      else if cubeFaceAxis i ≠ 1 ∧ cubeFaceAxis j ≠ 1 then 1 else 2
    have := congrArg (fun p : R3 => p.ofLp free) heq
    fin_cases i <;> fin_cases j <;>
      simp [cubeEdgePoint, cubeFacesAdjacent, cubeFaceAxis, coord_ofLp, free] at h this <;>
      norm_num at this

/-- The cube cut is an unfolding cut. -/
@[category test, AMS 52]
lemma cubeCut_isUnfolding : IsUnfoldingCut cube cubeCut := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F G
    constructor <;> intro h <;> rcases h with ⟨i, j, hij, hadj, htree⟩
    · refine ⟨j, i, ?_, ?_, ?_⟩
      · exact Prod.ext (congrArg Prod.snd hij) (congrArg Prod.fst hij)
      · simpa [cubeFacesAdjacent, eq_comm] using hadj
      · intro hji
        exact htree (by
          fin_cases i <;> fin_cases j <;> simp [cubeTreeEdge] at hji ⊢)
    · refine ⟨j, i, ?_, ?_, ?_⟩
      · exact Prod.ext (congrArg Prod.snd hij) (congrArg Prod.fst hij)
      · simpa [cubeFacesAdjacent, eq_comm] using hadj
      · intro hji
        exact htree (by
          fin_cases i <;> fin_cases j <;> simp [cubeTreeEdge] at hji ⊢)
  · intro e he
    rcases he with ⟨i, j, rfl, hadj, _⟩
    exact ⟨cubeFace_isFacet i, cubeFace_isFacet j, cubeFace_adjacent hadj⟩
  · intro F G hF hG
    rcases cube_facet_eq_face hF with ⟨i, rfl⟩
    rcases cube_facet_eq_face hG with ⟨j, rfl⟩
    have hstep : ∀ a b : Fin 6, cubeTreeEdge a b →
        UncutAdjacent cube cubeCut (cubeFace a) (cubeFace b) := by
      intro a b hab
      refine ⟨cubeFace_isFacet a, cubeFace_isFacet b, cubeFace_adjacent ?_, ?_⟩
      · fin_cases a <;> fin_cases b <;> simp [cubeTreeEdge, cubeFacesAdjacent, cubeFaceAxis] at hab ⊢
      · intro hcut
        rcases hcut with ⟨a', b', heq, _, hnot⟩
        have ha := cubeFace_injective (congrArg Prod.fst heq).symm
        have hb := cubeFace_injective (congrArg Prod.snd heq).symm
        exact hnot (by simpa [ha, hb] using hab)
    have hto0 : ∀ a : Fin 6, Relation.ReflTransGen (UncutAdjacent cube cubeCut)
        (cubeFace a) (cubeFace 0) := by
      intro a
      fin_cases a
      · exact Relation.ReflTransGen.refl
      · exact (Relation.ReflTransGen.single (hstep 1 3 (by simp [cubeTreeEdge]))).tail
          (hstep 3 0 (by simp [cubeTreeEdge]))
      · exact Relation.ReflTransGen.single (hstep 2 0 (by simp [cubeTreeEdge]))
      · exact Relation.ReflTransGen.single (hstep 3 0 (by simp [cubeTreeEdge]))
      · exact Relation.ReflTransGen.single (hstep 4 0 (by simp [cubeTreeEdge]))
      · exact Relation.ReflTransGen.single (hstep 5 0 (by simp [cubeTreeEdge]))
    have hfrom0 : ∀ a : Fin 6, Relation.ReflTransGen (UncutAdjacent cube cubeCut)
        (cubeFace 0) (cubeFace a) := by
      intro a
      fin_cases a
      · exact Relation.ReflTransGen.refl
      · exact (Relation.ReflTransGen.single (hstep 0 3 (by simp [cubeTreeEdge]))).tail
          (hstep 3 1 (by simp [cubeTreeEdge]))
      · exact Relation.ReflTransGen.single (hstep 0 2 (by simp [cubeTreeEdge]))
      · exact Relation.ReflTransGen.single (hstep 0 3 (by simp [cubeTreeEdge]))
      · exact Relation.ReflTransGen.single (hstep 0 4 (by simp [cubeTreeEdge]))
      · exact Relation.ReflTransGen.single (hstep 0 5 (by simp [cubeTreeEdge]))
    exact (hto0 i).trans (hfrom0 j)
  · -- The uncut dual graph is a tree, so it has no cycle.
    rintro ⟨n, v, hinj, hstep, hclose⟩
    have hface : ∀ k, ∃ i : Fin 6, v k = cubeFace i := by
      intro k
      by_cases hk : k.1 = 0
      · have : k = 0 := Fin.ext hk
        subst this
        exact cube_facet_eq_face hclose.2.1
      · have hklt : k.1 - 1 < n + 2 := by omega
        have hsucc : (⟨k.1 - 1, hklt⟩ : Fin (n + 2)).succ = k := by
          ext
          simp [Fin.succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
        have := cube_facet_eq_face (hstep ⟨k.1 - 1, hklt⟩).2.1
        rwa [hsucc] at this
    -- A cycle of length at least 3 cannot occur in this tree.
    have htree_of_uncut : ∀ a b : Fin 6,
        UncutAdjacent cube cubeCut (cubeFace a) (cubeFace b) → cubeTreeEdge a b := by
      intro a b hab
      rcases hab with ⟨_, _, hadj, hcut⟩
      rcases hadj with ⟨hneFace, x, y, hx, hy, hxy⟩
      by_contra hnot
      have hadjAxis : cubeFacesAdjacent a b := by
        by_contra haxis
        have hsame : cubeFaceAxis a = cubeFaceAxis b := by
          simpa [cubeFacesAdjacent] using haxis
        have hne : a ≠ b := fun heq => hneFace (by rw [heq])
        have hxA : x.ofLp (cubeFaceAxis a) = cubeFaceSign a := hx.1.2
        have hxB : x.ofLp (cubeFaceAxis b) = cubeFaceSign b := hx.2.2
        rw [← hsame] at hxB
        have hsign : cubeFaceSign a = cubeFaceSign b := hxA.symm.trans hxB
        fin_cases a <;> fin_cases b <;>
          simp [cubeFaceAxis, cubeFaceSign] at hsame hne hsign <;> norm_num at hsign
      exact hcut ⟨a, b, rfl, hadjAxis, hnot⟩
    choose idx hidx using hface
    have hinjIdx : Function.Injective idx := by
      intro a b hab
      apply hinj
      simp [hidx a, hidx b, hab]
    have htreeStep : ∀ k : Fin (n + 2), cubeTreeEdge (idx k.castSucc) (idx k.succ) := by
      intro k
      apply htree_of_uncut
      simpa [hidx] using hstep k
    have htreeClose : cubeTreeEdge (idx (Fin.last (n + 2))) (idx 0) := by
      apply htree_of_uncut
      simpa [hidx] using hclose
    have hsymmTree : ∀ a b, cubeTreeEdge a b → cubeTreeEdge b a := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [cubeTreeEdge] at hab ⊢
    have huniq : ∀ i j : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → cubeTreeEdge i j →
        j = if i = 1 then 3 else 0 := by
      intro i j hi hj
      fin_cases i <;> fin_cases j <;> simp [cubeTreeEdge] at hi hj ⊢
    have hleaf : ∀ k, ¬ (idx k = 1 ∨ idx k = 2 ∨ idx k = 4 ∨ idx k = 5) := by
      intro k hk
      have hklt3 : k.1 < n + 3 := k.2
      let prev : Fin (n + 3) :=
        if h0 : k.1 = 0 then Fin.last (n + 2) else ⟨k.1 - 1, by omega⟩
      let next : Fin (n + 3) :=
        if hlast : k.1 = n + 2 then 0 else ⟨k.1 + 1, by omega⟩
      have hprev : cubeTreeEdge (idx k) (idx prev) := by
        by_cases h0 : k.1 = 0
        · have hk0 : k = 0 := Fin.ext h0
          subst hk0
          simpa [prev] using hsymmTree _ _ htreeClose
        · have hkpred : k.1 - 1 < n + 2 := by omega
          have hprevEq : prev = (⟨k.1 - 1, hkpred⟩ : Fin (n + 2)).castSucc := by
            apply Fin.ext
            simp [prev, h0, Fin.castSucc]
          have hkEq : k = (⟨k.1 - 1, hkpred⟩ : Fin (n + 2)).succ := by
            apply Fin.ext
            simp [Fin.succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
          have := htreeStep ⟨k.1 - 1, hkpred⟩
          rw [← hprevEq, ← hkEq] at this
          exact hsymmTree _ _ this
      have hnext : cubeTreeEdge (idx k) (idx next) := by
        by_cases hlast : k.1 = n + 2
        · have hkLast : k = Fin.last (n + 2) := Fin.ext (by simp [Fin.last, hlast])
          subst hkLast
          have : next = 0 := by simp [next, Fin.last]
          rw [this]
          exact htreeClose
        · have hklt : k.1 < n + 2 := by omega
          have hkEq : k = (⟨k.1, hklt⟩ : Fin (n + 2)).castSucc := Fin.ext (by simp [Fin.castSucc])
          have hnextEq : next = (⟨k.1, hklt⟩ : Fin (n + 2)).succ := by
            apply Fin.ext
            have hnextVal : next.1 = k.1 + 1 := by simp [next, hlast]
            have hsuccVal : ((⟨k.1, hklt⟩ : Fin (n + 2)).succ).1 = k.1 + 1 := by
              simp
            rw [hnextVal, hsuccVal]
          have := htreeStep ⟨k.1, hklt⟩
          rwa [← hkEq, ← hnextEq] at this
      have hp := huniq (idx k) (idx prev) hk hprev
      have hn := huniq (idx k) (idx next) hk hnext
      have hidxEq : idx prev = idx next := hp.trans hn.symm
      have hprevNext : prev ≠ next := by
        intro heq
        have hpval : prev.1 = if k.1 = 0 then n + 2 else k.1 - 1 := by
          by_cases h0 : k.1 = 0 <;> simp [prev, h0, Fin.last]
        have hnval : next.1 = if k.1 = n + 2 then 0 else k.1 + 1 := by
          by_cases hlast : k.1 = n + 2
          · simp [next, hlast]
          · simp [next, hlast]
        have hval : prev.1 = next.1 := congrArg Fin.val heq
        by_cases h0 : k.1 = 0
        · have hprev0 : prev.1 = n + 2 := by simpa [h0] using hpval
          by_cases hlast : k.1 = n + 2
          · omega
          · have hnext0 : next.1 = k.1 + 1 := by simpa [hlast] using hnval
            omega
        · have hprev0 : prev.1 = k.1 - 1 := by simpa [h0] using hpval
          by_cases hlast : k.1 = n + 2
          · have hnext0 : next.1 = 0 := by simpa [hlast] using hnval
            omega
          · have hnext0 : next.1 = k.1 + 1 := by simpa [hlast] using hnval
            omega
      exact hprevNext (hinjIdx hidxEq)
    have honly : ∀ k, idx k = 0 ∨ idx k = 3 := by
      intro k
      have hk := hleaf k
      generalize hi : idx k = i
      fin_cases i <;> simp_all
    have hle : Fintype.card (Fin (n + 3)) ≤ Fintype.card (Fin 2) := by
      refine Fintype.card_le_of_injective (fun k => if idx k = 0 then (0 : Fin 2) else 1) ?_
      intro a b hab
      have ha := honly a
      have hb := honly b
      apply hinjIdx
      by_cases ha0 : idx a = 0 <;> by_cases hb0 : idx b = 0 <;> simp_all
    have : n + 3 ≤ 2 := by simp at hle
    omega

/-- The linear part of the rigid motion that flattens each cube face. -/
noncomputable def cubeLinear (i : Fin 6) (x : R3) : R3 :=
  match i with
  | 0 => x
  | 1 => coord (x.ofLp 0) (-x.ofLp 1) (-x.ofLp 2)
  | 2 => coord (x.ofLp 0) (-x.ofLp 2) (x.ofLp 1)
  | 3 => coord (x.ofLp 0) (x.ofLp 2) (-x.ofLp 1)
  | 4 => coord (-x.ofLp 2) (x.ofLp 1) (x.ofLp 0)
  | 5 => coord (x.ofLp 2) (x.ofLp 1) (-x.ofLp 0)

/-- The translation that places each flattened cube face in the plane `z = 0`. -/
noncomputable def cubeShift (i : Fin 6) : R3 :=
  match i with
  | 0 => coord 0 0 1
  | 1 => coord 0 4 1
  | 2 => coord 0 (-2) 1
  | 3 => coord 0 2 1
  | 4 => coord (-2) 0 1
  | 5 => coord 2 0 1

/-- Cube faces are equal exactly when their indices are equal. -/
@[category test, AMS 52, simp]
lemma cubeFace_eq_iff {i j : Fin 6} : cubeFace i = cubeFace j ↔ i = j :=
  ⟨cubeFace_injective, fun h => by rw [h]⟩

/-- The cube placement agrees with a rigid motion on each face. -/
@[category test, AMS 52]
lemma cubePlace_eq_rigid (i : Fin 6) {x : R3} (hx : x ∈ cubeFace i) :
    cubePlace (cubeFace i) x = cubeLinear i x + cubeShift i := by
  have hsign : x.ofLp (cubeFaceAxis i) = cubeFaceSign i := hx.2
  fin_cases i <;> simp [cubeFaceAxis, cubeFaceSign] at hsign <;>
    ext j <;> fin_cases j <;>
    simp [cubePlace, cubeLinear, cubeShift, coord_ofLp, hsign] <;> ring

/-- Each flattening map preserves Euclidean norm. -/
@[category test, AMS 52]
lemma cubeLinear_norm (i : Fin 6) (x : R3) : ‖cubeLinear i x‖ = ‖x‖ := by
  have hsq : ‖cubeLinear i x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    fin_cases i <;> simp [cubeLinear, coord_ofLp, Fin.sum_univ_three] <;> ring
  have h1 : 0 ≤ ‖cubeLinear i x‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

/-- Each flattening map is surjective. -/
@[category test, AMS 52]
lemma cubeLinear_surjective (i : Fin 6) : Function.Surjective (cubeLinear i) := by
  intro y
  fin_cases i
  · exact ⟨y, by simp [cubeLinear]⟩
  · refine ⟨coord (y.ofLp 0) (-y.ofLp 1) (-y.ofLp 2), ?_⟩
    ext j; fin_cases j <;> simp [cubeLinear, coord_ofLp]
  · refine ⟨coord (y.ofLp 0) (y.ofLp 2) (-y.ofLp 1), ?_⟩
    ext j; fin_cases j <;> simp [cubeLinear, coord_ofLp]
  · refine ⟨coord (y.ofLp 0) (-y.ofLp 2) (y.ofLp 1), ?_⟩
    ext j; fin_cases j <;> simp [cubeLinear, coord_ofLp]
  · refine ⟨coord (y.ofLp 2) (y.ofLp 1) (-y.ofLp 0), ?_⟩
    ext j; fin_cases j <;> simp [cubeLinear, coord_ofLp]
  · refine ⟨coord (-y.ofLp 2) (y.ofLp 1) (y.ofLp 0), ?_⟩
    ext j; fin_cases j <;> simp [cubeLinear, coord_ofLp]

/-- Each flattening map is linear. -/
@[category test, AMS 52]
lemma cubeLinear_add (i : Fin 6) (x y : R3) :
    cubeLinear i (x + y) = cubeLinear i x + cubeLinear i y := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [cubeLinear, coord_ofLp] <;> ring

@[category test, AMS 52]
lemma cubeLinear_smul (i : Fin 6) (c : ℝ) (x : R3) :
    cubeLinear i (c • x) = c • cubeLinear i x := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [cubeLinear, coord_ofLp]

/-- The orientation-preserving isometry that flattens a cube face. -/
noncomputable def cubeIso (i : Fin 6) : R3 ≃ₗᵢ[ℝ] R3 :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := cubeLinear i
          map_add' := cubeLinear_add i
          map_smul' := cubeLinear_smul i }
      norm_map' := cubeLinear_norm i }
    (cubeLinear_surjective i)

/-- Each flattening isometry preserves orientation. -/
@[category test, AMS 52]
lemma cubeIso_det (i : Fin 6) :
    LinearMap.det ((cubeIso i).toLinearEquiv : R3 →ₗ[ℝ] R3) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hmap : ((cubeIso i).toLinearEquiv : R3 →ₗ[ℝ] R3) =
      { toFun := cubeLinear i
        map_add' := cubeLinear_add i
        map_smul' := cubeLinear_smul i } := by
    ext x
    simp [cubeIso]
  rw [hmap]
  suffices hdet : Matrix.det (LinearMap.toMatrix b b
      { toFun := cubeLinear i, map_add' := cubeLinear_add i, map_smul' := cubeLinear_smul i }) = 1 by
    rwa [LinearMap.det_toMatrix] at hdet
  fin_cases i
  · have hM : LinearMap.toMatrix b b
        { toFun := cubeLinear 0, map_add' := cubeLinear_add 0, map_smul' := cubeLinear_smul 0 } =
          !![1, 0, 0; 0, 1, 0; 0, 0, 1] := by
      ext r c
      simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      fin_cases r <;> fin_cases c <;> simp [cubeLinear]
    simp [hM, Matrix.det_fin_three]
  · have hM : LinearMap.toMatrix b b
        { toFun := cubeLinear 1, map_add' := cubeLinear_add 1, map_smul' := cubeLinear_smul 1 } =
          !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
      ext r c
      simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      fin_cases r <;> fin_cases c <;> simp [cubeLinear, coord_ofLp]
    simp [hM, Matrix.det_fin_three]
  · have hM : LinearMap.toMatrix b b
        { toFun := cubeLinear 2, map_add' := cubeLinear_add 2, map_smul' := cubeLinear_smul 2 } =
          !![1, 0, 0; 0, 0, -1; 0, 1, 0] := by
      ext r c
      simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      fin_cases r <;> fin_cases c <;> simp [cubeLinear, coord_ofLp]
    simp [hM, Matrix.det_fin_three]
  · have hM : LinearMap.toMatrix b b
        { toFun := cubeLinear 3, map_add' := cubeLinear_add 3, map_smul' := cubeLinear_smul 3 } =
          !![1, 0, 0; 0, 0, 1; 0, -1, 0] := by
      ext r c
      simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      fin_cases r <;> fin_cases c <;> simp [cubeLinear, coord_ofLp]
    simp [hM, Matrix.det_fin_three]
  · have hM : LinearMap.toMatrix b b
        { toFun := cubeLinear 4, map_add' := cubeLinear_add 4, map_smul' := cubeLinear_smul 4 } =
          !![0, 0, -1; 0, 1, 0; 1, 0, 0] := by
      ext r c
      simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      fin_cases r <;> fin_cases c <;> simp [cubeLinear, coord_ofLp]
    simp [hM, Matrix.det_fin_three]
  · have hM : LinearMap.toMatrix b b
        { toFun := cubeLinear 5, map_add' := cubeLinear_add 5, map_smul' := cubeLinear_smul 5 } =
          !![0, 0, 1; 0, 1, 0; -1, 0, 0] := by
      ext r c
      simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      fin_cases r <;> fin_cases c <;> simp [cubeLinear, coord_ofLp]
    simp [hM, Matrix.det_fin_three]

/-- The inner product with a standard basis vector is the corresponding coordinate. -/
@[category test, AMS 52]
lemma inner_single_coord (k : Fin 3) (x : R3) :
    inner ℝ (EuclideanSpace.single k 1) x = x.ofLp k := by
  fin_cases k <;> simp [inner_coord_sum]

/-- A placed cube face lies in its closed coordinate rectangle. -/
@[category test, AMS 52]
lemma cubePlace_closed_bounds (i : Fin 6) {p : R3} (hp : p ∈ cubeFace i) :
    let q := cubePlace (cubeFace i) p
    q.ofLp 2 = 0 ∧
      match i with
      | 0 => |q.ofLp 0| ≤ 1 ∧ |q.ofLp 1| ≤ 1
      | 1 => |q.ofLp 0| ≤ 1 ∧ 3 ≤ q.ofLp 1 ∧ q.ofLp 1 ≤ 5
      | 2 => |q.ofLp 0| ≤ 1 ∧ -3 ≤ q.ofLp 1 ∧ q.ofLp 1 ≤ -1
      | 3 => |q.ofLp 0| ≤ 1 ∧ 1 ≤ q.ofLp 1 ∧ q.ofLp 1 ≤ 3
      | 4 => -3 ≤ q.ofLp 0 ∧ q.ofLp 0 ≤ -1 ∧ |q.ofLp 1| ≤ 1
      | 5 => 1 ≤ q.ofLp 0 ∧ q.ofLp 0 ≤ 3 ∧ |q.ofLp 1| ≤ 1 := by
  have hb : ∀ k, |p.ofLp k| ≤ 1 := fun k => cube_coord_bound hp.1 k
  have hs : p.ofLp (cubeFaceAxis i) = cubeFaceSign i := hp.2
  fin_cases i
  · simp [cubePlace, coord_ofLp]
    exact ⟨hb 0, hb 1⟩
  · have hs2 : p.ofLp 2 = 1 := by simpa [cubeFaceAxis, cubeFaceSign] using hs
    simp [cubePlace, coord_ofLp]
    have h1 := abs_le.mp (hb 1)
    exact ⟨hb 0, by linarith, by linarith⟩
  · have hs1 : p.ofLp 1 = -1 := by simpa [cubeFaceAxis, cubeFaceSign] using hs
    simp [cubePlace, coord_ofLp]
    have h2 := abs_le.mp (hb 2)
    exact ⟨hb 0, by linarith, by linarith⟩
  · have hs1 : p.ofLp 1 = 1 := by simpa [cubeFaceAxis, cubeFaceSign] using hs
    simp [cubePlace, coord_ofLp]
    have h2 := abs_le.mp (hb 2)
    exact ⟨hb 0, by linarith, by linarith⟩
  · have hs0 : p.ofLp 0 = -1 := by simpa [cubeFaceAxis, cubeFaceSign] using hs
    simp [cubePlace, coord_ofLp]
    have h2 := abs_le.mp (hb 2)
    exact ⟨by linarith, by linarith, hb 1⟩
  · have hs0 : p.ofLp 0 = 1 := by simpa [cubeFaceAxis, cubeFaceSign] using hs
    simp [cubePlace, coord_ofLp]
    have h2 := abs_le.mp (hb 2)
    exact ⟨by linarith, by linarith, hb 1⟩

/-- The cube has a net. -/
@[category test, AMS 52]
theorem cube_has_net :
    ∃ (cut : Set (Set R3 × Set R3)) (place : Set R3 → R3 → R3),
      IsNet cube cut place := by
  refine ⟨cubeCut, cubePlace, cube_isConvexPolyhedron, cubeCut_isUnfolding, ?_, ?_, ?_, ?_⟩
  · intro F hF
    rcases cube_facet_eq_face hF with ⟨i, rfl⟩
    refine ⟨cubeIso i, cubeShift i, cubeIso_det i, ?_⟩
    intro x hx
    simpa [cubeIso] using cubePlace_eq_rigid i hx
  · intro F hF x hx
    rcases cube_facet_eq_face hF with ⟨i, rfl⟩
    fin_cases i <;> simp [cubePlace, coord_ofLp]
  · intro F G hFG
    rcases hFG with ⟨hF, hG, hadj, hcut⟩
    rcases cube_facet_eq_face hF with ⟨i, rfl⟩
    rcases cube_facet_eq_face hG with ⟨j, rfl⟩
    intro x hx
    have htree : cubeTreeEdge i j := by
      by_contra hnot
      have hadjAxis : cubeFacesAdjacent i j := by
        by_contra haxis
        have hsame : cubeFaceAxis i = cubeFaceAxis j := by
          simpa [cubeFacesAdjacent] using haxis
        obtain ⟨p, _, hp, _, _⟩ := hadj.2
        have hpI : p.ofLp (cubeFaceAxis i) = cubeFaceSign i := hp.1.2
        have hpJ : p.ofLp (cubeFaceAxis j) = cubeFaceSign j := hp.2.2
        rw [← hsame] at hpJ
        have hsign : cubeFaceSign i = cubeFaceSign j := hpI.symm.trans hpJ
        have hne : i ≠ j := fun hij => hadj.1 (by rw [hij])
        fin_cases i <;> fin_cases j <;>
          simp [cubeFaceAxis, cubeFaceSign] at hsame hne hsign <;> norm_num at hsign
      exact hcut ⟨i, j, rfl, hadjAxis, hnot⟩
    have hxI : x ∈ cubeFace i := hx.1
    have hxJ : x ∈ cubeFace j := hx.2
    have hsignI : x.ofLp (cubeFaceAxis i) = cubeFaceSign i := hxI.2
    have hsignJ : x.ofLp (cubeFaceAxis j) = cubeFaceSign j := hxJ.2
    fin_cases i <;> fin_cases j <;>
      simp [cubeTreeEdge, cubeFaceAxis, cubeFaceSign] at htree hsignI hsignJ <;>
      simp [cubePlace, hsignI, hsignJ] <;> ring
  · intro F G hF hG hne
    rcases cube_facet_eq_face hF with ⟨i, rfl⟩
    rcases cube_facet_eq_face hG with ⟨j, rfl⟩
    have hij : i ≠ j := fun h => hne (by rw [h])
    have hle_side : ∀ (a : Fin 6) (k : Fin 3) (c : ℝ),
        (∀ p ∈ cubeFace a, (cubePlace (cubeFace a) p).ofLp k ≤ c) →
          ∀ x ∈ cubePlace (cubeFace a) '' cubeFace a,
            inner ℝ (EuclideanSpace.single k 1) x ≤ c := by
      intro a k c hbound x hx
      rcases hx with ⟨p, hp, rfl⟩
      rw [inner_single_coord]
      exact hbound p hp
    have hge_side : ∀ (a : Fin 6) (k : Fin 3) (c : ℝ),
        (∀ p ∈ cubeFace a, c ≤ (cubePlace (cubeFace a) p).ofLp k) →
          ∀ x ∈ cubePlace (cubeFace a) '' cubeFace a,
            c ≤ inner ℝ (EuclideanSpace.single k 1) x := by
      intro a k c hbound x hx
      rcases hx with ⟨p, hp, rfl⟩
      rw [inner_single_coord]
      exact hbound p hp
    have hnormal : ∀ k : Fin 3, EuclideanSpace.single k (1 : ℝ) ≠ 0 := by
      intro k hk
      have := congrArg (fun v : R3 => v.ofLp k) hk
      simp at this
    have bound0x : ∀ p ∈ cubeFace 0, |(cubePlace (cubeFace 0) p).ofLp 0| ≤ 1 := by
      intro p hp; have hb := cubePlace_closed_bounds 0 hp; dsimp at hb; exact hb.2.1
    have bound0y : ∀ p ∈ cubeFace 0, |(cubePlace (cubeFace 0) p).ofLp 1| ≤ 1 := by
      intro p hp; have hb := cubePlace_closed_bounds 0 hp; dsimp at hb; exact hb.2.2
    have bound1x : ∀ p ∈ cubeFace 1, |(cubePlace (cubeFace 1) p).ofLp 0| ≤ 1 := by
      intro p hp; have hb := cubePlace_closed_bounds 1 hp; dsimp at hb; exact hb.2.1
    have bound1y : ∀ p ∈ cubeFace 1, 3 ≤ (cubePlace (cubeFace 1) p).ofLp 1 := by
      intro p hp; have hb := cubePlace_closed_bounds 1 hp; dsimp at hb; exact hb.2.2.1
    have bound2x : ∀ p ∈ cubeFace 2, |(cubePlace (cubeFace 2) p).ofLp 0| ≤ 1 := by
      intro p hp; have hb := cubePlace_closed_bounds 2 hp; dsimp at hb; exact hb.2.1
    have bound2y : ∀ p ∈ cubeFace 2, (cubePlace (cubeFace 2) p).ofLp 1 ≤ -1 := by
      intro p hp; have hb := cubePlace_closed_bounds 2 hp; dsimp at hb; exact hb.2.2.2
    have bound3x : ∀ p ∈ cubeFace 3, |(cubePlace (cubeFace 3) p).ofLp 0| ≤ 1 := by
      intro p hp; have hb := cubePlace_closed_bounds 3 hp; dsimp at hb; exact hb.2.1
    have bound3y : ∀ p ∈ cubeFace 3, 1 ≤ (cubePlace (cubeFace 3) p).ofLp 1 := by
      intro p hp; have hb := cubePlace_closed_bounds 3 hp; dsimp at hb; exact hb.2.2.1
    have bound3y' : ∀ p ∈ cubeFace 3, (cubePlace (cubeFace 3) p).ofLp 1 ≤ 3 := by
      intro p hp; have hb := cubePlace_closed_bounds 3 hp; dsimp at hb; exact hb.2.2.2
    have bound4x : ∀ p ∈ cubeFace 4, (cubePlace (cubeFace 4) p).ofLp 0 ≤ -1 := by
      intro p hp; have hb := cubePlace_closed_bounds 4 hp; dsimp at hb; exact hb.2.2.1
    have bound5x : ∀ p ∈ cubeFace 5, 1 ≤ (cubePlace (cubeFace 5) p).ofLp 0 := by
      intro p hp; have hb := cubePlace_closed_bounds 5 hp; dsimp at hb; exact hb.2.1
    -- Separate each ordered pair of placed rectangles by a coordinate plane.
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · refine ⟨EuclideanSpace.single 1 1, 1, hnormal 1, Or.inl ⟨?_, ?_⟩⟩
      · exact hle_side 0 1 1 fun p hp => (abs_le.mp (bound0y p hp)).2
      · exact hge_side 1 1 1 fun p hp => le_trans (by norm_num) (bound1y p hp)
    · refine ⟨EuclideanSpace.single 1 1, -1, hnormal 1, Or.inr ⟨?_, ?_⟩⟩
      · exact hge_side 0 1 (-1) fun p hp => (abs_le.mp (bound0y p hp)).1
      · exact hle_side 2 1 (-1) fun p hp => bound2y p hp
    · refine ⟨EuclideanSpace.single 1 1, 1, hnormal 1, Or.inl ⟨?_, ?_⟩⟩
      · exact hle_side 0 1 1 fun p hp => (abs_le.mp (bound0y p hp)).2
      · exact hge_side 3 1 1 fun p hp => bound3y p hp
    · refine ⟨EuclideanSpace.single 0 1, -1, hnormal 0, Or.inr ⟨?_, ?_⟩⟩
      · exact hge_side 0 0 (-1) fun p hp => (abs_le.mp (bound0x p hp)).1
      · exact hle_side 4 0 (-1) fun p hp => bound4x p hp
    · refine ⟨EuclideanSpace.single 0 1, 1, hnormal 0, Or.inl ⟨?_, ?_⟩⟩
      · exact hle_side 0 0 1 fun p hp => (abs_le.mp (bound0x p hp)).2
      · exact hge_side 5 0 1 fun p hp => bound5x p hp
    · refine ⟨EuclideanSpace.single 1 1, 1, hnormal 1, Or.inr ⟨?_, ?_⟩⟩
      · exact hge_side 1 1 1 fun p hp => le_trans (by norm_num) (bound1y p hp)
      · exact hle_side 0 1 1 fun p hp => (abs_le.mp (bound0y p hp)).2
    · exact (hij rfl).elim
    · refine ⟨EuclideanSpace.single 1 1, 0, hnormal 1, Or.inr ⟨?_, ?_⟩⟩
      · exact hge_side 1 1 0 fun p hp => le_trans (by norm_num) (bound1y p hp)
      · exact hle_side 2 1 0 fun p hp => le_trans (bound2y p hp) (by norm_num)
    · refine ⟨EuclideanSpace.single 1 1, 3, hnormal 1, Or.inr ⟨?_, ?_⟩⟩
      · exact hge_side 1 1 3 fun p hp => bound1y p hp
      · exact hle_side 3 1 3 fun p hp => bound3y' p hp
    · refine ⟨EuclideanSpace.single 0 1, -1, hnormal 0, Or.inr ⟨?_, ?_⟩⟩
      · exact hge_side 1 0 (-1) fun p hp => (abs_le.mp (bound1x p hp)).1
      · exact hle_side 4 0 (-1) fun p hp => bound4x p hp
    · refine ⟨EuclideanSpace.single 0 1, 1, hnormal 0, Or.inl ⟨?_, ?_⟩⟩
      · exact hle_side 1 0 1 fun p hp => (abs_le.mp (bound1x p hp)).2
      · exact hge_side 5 0 1 fun p hp => bound5x p hp
    · refine ⟨EuclideanSpace.single 1 1, -1, hnormal 1, Or.inl ⟨?_, ?_⟩⟩
      · exact hle_side 2 1 (-1) fun p hp => bound2y p hp
      · exact hge_side 0 1 (-1) fun p hp => (abs_le.mp (bound0y p hp)).1
    · refine ⟨EuclideanSpace.single 1 1, 0, hnormal 1, Or.inl ⟨?_, ?_⟩⟩
      · exact hle_side 2 1 0 fun p hp => le_trans (bound2y p hp) (by norm_num)
      · exact hge_side 1 1 0 fun p hp => le_trans (by norm_num) (bound1y p hp)
    · exact (hij rfl).elim
    · refine ⟨EuclideanSpace.single 1 1, 0, hnormal 1, Or.inl ⟨?_, ?_⟩⟩
      · exact hle_side 2 1 0 fun p hp => le_trans (bound2y p hp) (by norm_num)
      · exact hge_side 3 1 0 fun p hp => le_trans (by norm_num) (bound3y p hp)
    · refine ⟨EuclideanSpace.single 0 1, -1, hnormal 0, Or.inr ⟨?_, ?_⟩⟩
      · exact hge_side 2 0 (-1) fun p hp => (abs_le.mp (bound2x p hp)).1
      · exact hle_side 4 0 (-1) fun p hp => bound4x p hp
    · refine ⟨EuclideanSpace.single 0 1, 1, hnormal 0, Or.inl ⟨?_, ?_⟩⟩
      · exact hle_side 2 0 1 fun p hp => (abs_le.mp (bound2x p hp)).2
      · exact hge_side 5 0 1 fun p hp => bound5x p hp
    · refine ⟨EuclideanSpace.single 1 1, 1, hnormal 1, Or.inr ⟨?_, ?_⟩⟩
      · exact hge_side 3 1 1 fun p hp => bound3y p hp
      · exact hle_side 0 1 1 fun p hp => (abs_le.mp (bound0y p hp)).2
    · refine ⟨EuclideanSpace.single 1 1, 3, hnormal 1, Or.inl ⟨?_, ?_⟩⟩
      · exact hle_side 3 1 3 fun p hp => bound3y' p hp
      · exact hge_side 1 1 3 fun p hp => bound1y p hp
    · refine ⟨EuclideanSpace.single 1 1, 0, hnormal 1, Or.inr ⟨?_, ?_⟩⟩
      · exact hge_side 3 1 0 fun p hp => le_trans (by norm_num) (bound3y p hp)
      · exact hle_side 2 1 0 fun p hp => le_trans (bound2y p hp) (by norm_num)
    · exact (hij rfl).elim
    · refine ⟨EuclideanSpace.single 0 1, -1, hnormal 0, Or.inr ⟨?_, ?_⟩⟩
      · exact hge_side 3 0 (-1) fun p hp => (abs_le.mp (bound3x p hp)).1
      · exact hle_side 4 0 (-1) fun p hp => bound4x p hp
    · refine ⟨EuclideanSpace.single 0 1, 1, hnormal 0, Or.inl ⟨?_, ?_⟩⟩
      · exact hle_side 3 0 1 fun p hp => (abs_le.mp (bound3x p hp)).2
      · exact hge_side 5 0 1 fun p hp => bound5x p hp
    · refine ⟨EuclideanSpace.single 0 1, -1, hnormal 0, Or.inl ⟨?_, ?_⟩⟩
      · exact hle_side 4 0 (-1) fun p hp => bound4x p hp
      · exact hge_side 0 0 (-1) fun p hp => (abs_le.mp (bound0x p hp)).1
    · refine ⟨EuclideanSpace.single 0 1, -1, hnormal 0, Or.inl ⟨?_, ?_⟩⟩
      · exact hle_side 4 0 (-1) fun p hp => bound4x p hp
      · exact hge_side 1 0 (-1) fun p hp => (abs_le.mp (bound1x p hp)).1
    · refine ⟨EuclideanSpace.single 0 1, -1, hnormal 0, Or.inl ⟨?_, ?_⟩⟩
      · exact hle_side 4 0 (-1) fun p hp => bound4x p hp
      · exact hge_side 2 0 (-1) fun p hp => (abs_le.mp (bound2x p hp)).1
    · refine ⟨EuclideanSpace.single 0 1, -1, hnormal 0, Or.inl ⟨?_, ?_⟩⟩
      · exact hle_side 4 0 (-1) fun p hp => bound4x p hp
      · exact hge_side 3 0 (-1) fun p hp => (abs_le.mp (bound3x p hp)).1
    · exact (hij rfl).elim
    · refine ⟨EuclideanSpace.single 0 1, 0, hnormal 0, Or.inl ⟨?_, ?_⟩⟩
      · exact hle_side 4 0 0 fun p hp => le_trans (bound4x p hp) (by norm_num)
      · exact hge_side 5 0 0 fun p hp => le_trans (by norm_num) (bound5x p hp)
    · refine ⟨EuclideanSpace.single 0 1, 1, hnormal 0, Or.inr ⟨?_, ?_⟩⟩
      · exact hge_side 5 0 1 fun p hp => bound5x p hp
      · exact hle_side 0 0 1 fun p hp => (abs_le.mp (bound0x p hp)).2
    · refine ⟨EuclideanSpace.single 0 1, 1, hnormal 0, Or.inr ⟨?_, ?_⟩⟩
      · exact hge_side 5 0 1 fun p hp => bound5x p hp
      · exact hle_side 1 0 1 fun p hp => (abs_le.mp (bound1x p hp)).2
    · refine ⟨EuclideanSpace.single 0 1, 1, hnormal 0, Or.inr ⟨?_, ?_⟩⟩
      · exact hge_side 5 0 1 fun p hp => bound5x p hp
      · exact hle_side 2 0 1 fun p hp => (abs_le.mp (bound2x p hp)).2
    · refine ⟨EuclideanSpace.single 0 1, 1, hnormal 0, Or.inr ⟨?_, ?_⟩⟩
      · exact hge_side 5 0 1 fun p hp => bound5x p hp
      · exact hle_side 3 0 1 fun p hp => (abs_le.mp (bound3x p hp)).2
    · refine ⟨EuclideanSpace.single 0 1, 0, hnormal 0, Or.inr ⟨?_, ?_⟩⟩
      · exact hge_side 5 0 0 fun p hp => le_trans (by norm_num) (bound5x p hp)
      · exact hle_side 4 0 0 fun p hp => le_trans (bound4x p hp) (by norm_num)
    · exact (hij rfl).elim

/-- Noncrossing is symmetric in the two facets. -/
@[category test, AMS 52]
theorem nonoverlapping_symm {P : Set R3} {place : Set R3 → R3 → R3}
    (h : Nonoverlapping P place) {F G : Set R3}
    (hF : IsFacet P F) (hG : IsFacet P G) (hne : F ≠ G) :
    ∃ (a : R3) (c : ℝ), a ≠ 0 ∧
      (((∀ x ∈ place G '' G, inner ℝ a x ≤ c) ∧ ∀ x ∈ place F '' F, c ≤ inner ℝ a x) ∨
        ((∀ x ∈ place G '' G, c ≤ inner ℝ a x) ∧ ∀ x ∈ place F '' F, inner ℝ a x ≤ c)) := by
  rcases h F G hF hG hne with ⟨a, c, ha, hsep | hsep⟩
  · exact ⟨a, c, ha, Or.inr ⟨hsep.2, hsep.1⟩⟩
  · exact ⟨a, c, ha, Or.inl ⟨hsep.2, hsep.1⟩⟩

end BloomingNetsConjecture
