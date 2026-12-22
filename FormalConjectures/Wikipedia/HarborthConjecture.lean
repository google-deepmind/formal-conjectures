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
# Harborth's conjecture

Harborth's conjecture states that every planar graph has a planar drawing in which every edge is
a straight segment of integer length. Such a drawing is also called an *integral Fáry embedding*.
If true, the conjecture strengthens Fáry's theorem, which says that every planar graph has a
planar straight-line drawing.

A stronger variant, posed by Kleber (2008), asks in addition that all vertex coordinates be
integers.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Harborth%27s_conjecture)
- [Formal Conjectures issue #104](https://github.com/google-deepmind/formal-conjectures/issues/104)
- [Ha74] Harborth, H. (1974). *Aufgabe 664A*. Elemente der Mathematik 29, 14–15.
-/

@[expose] public section

open Set EuclideanGeometry

namespace HarborthConjecture

variable {V : Type*}

/--
A *planar straight-line drawing* of a graph $G$ is an injective placement $f$ of its vertices in
the plane $\mathbb{R}^2$ such that:
* no vertex lies on an edge that is not incident to it, and
* any two distinct edges meet only at a vertex they share (in particular, edges with no common
  vertex are disjoint).
-/
def IsPlanarStraightLineDrawing (G : SimpleGraph V) (f : V → ℝ²) : Prop :=
  Function.Injective f ∧
  (∀ ⦃u v w : V⦄, G.Adj u v → w ≠ u → w ≠ v → f w ∉ segment ℝ (f u) (f v)) ∧
  (∀ ⦃u v x y : V⦄, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
    segment ℝ (f u) (f v) ∩ segment ℝ (f x) (f y) ⊆
      f '' (({u, v} : Set V) ∩ {x, y}))

/--
A graph is *planar* if it has a planar straight-line drawing. By Fáry's theorem this agrees with
the usual topological definition of planarity for finite graphs.
-/
def IsPlanar (G : SimpleGraph V) : Prop :=
  ∃ f : V → ℝ², IsPlanarStraightLineDrawing G f

/-- A drawing has *integer edge lengths* if the distance between the endpoints of every edge is a
natural number. -/
def HasIntegerEdgeLengths (G : SimpleGraph V) (f : V → ℝ²) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∃ n : ℕ, dist (f u) (f v) = n

/-- A drawing has *integer coordinates* if both coordinates of every vertex are integers. -/
def HasIntegerCoordinates (f : V → ℝ²) : Prop :=
  ∀ v, ∃ a b : ℤ, f v = !₂[(a : ℝ), (b : ℝ)]

/--
**Harborth's conjecture.** Every finite planar graph has a planar straight-line drawing in which
every edge has integer length.
-/
@[category research open, AMS 5 52]
theorem harborth_conjecture {V : Type} [Fintype V] (G : SimpleGraph V) (hG : IsPlanar G) :
    ∃ f : V → ℝ², IsPlanarStraightLineDrawing G f ∧ HasIntegerEdgeLengths G f := by
  sorry

/--
**Kleber's strengthening (2008).** Every finite planar graph has a planar straight-line drawing in
which every edge has integer length and every vertex has integer coordinates.
-/
@[category research open, AMS 5 52]
theorem harborth_conjecture.variants.integer_coordinates {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : IsPlanar G) :
    ∃ f : V → ℝ², IsPlanarStraightLineDrawing G f ∧ HasIntegerEdgeLengths G f ∧
      HasIntegerCoordinates f := by
  sorry

/-! ### Sanity checks -/

/-- The coordinates of a point of a segment are the corresponding convex combinations of the
coordinates of the endpoints. -/
@[category API, AMS 5 52]
lemma exists_coords_of_mem_segment {p a b : ℝ²} (h : p ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p 0 = (1 - t) * a 0 + t * b 0 ∧
      p 1 = (1 - t) * a 1 + t * b 1 := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht.1, ht.2, by simp [AffineMap.lineMap_apply]; ring, by simp [AffineMap.lineMap_apply]; ring⟩

/-- The placement of $K_3$ as the $3$-$4$-$5$ right triangle. -/
def triangle : Fin 3 → ℝ² := ![!₂[0, 0], !₂[4, 0], !₂[0, 3]]

/-- The placement of $K_4$ as the $3$-$4$-$5$ right triangle with its circumcenter $(2, 3/2)$. -/
noncomputable def tetrahedron : Fin 4 → ℝ² := ![!₂[0, 0], !₂[4, 0], !₂[0, 3], !₂[2, 3 / 2]]

/-- The edge lengths of the $3$-$4$-$5$ triangle are $3$, $4$, $5$, and its circumradius is
$5/2$. -/
@[category test, AMS 5 52]
theorem triangle_dist :
    dist (triangle 0) (triangle 1) = 4 ∧ dist (triangle 0) (triangle 2) = 3 ∧
      dist (triangle 1) (triangle 2) = 5 ∧ dist (tetrahedron 3) (tetrahedron 1) = 5 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [triangle, tetrahedron, EuclideanSpace.dist_eq, Fin.sum_univ_two] <;>
    norm_num [Real.dist_eq]

/-- The $3$-$4$-$5$ triangle is a planar straight-line drawing of $K_3$ with integer edge
lengths. -/
@[category test, AMS 5 52]
theorem k3_integral_drawing :
    IsPlanarStraightLineDrawing (⊤ : SimpleGraph (Fin 3)) triangle ∧
      HasIntegerEdgeLengths (⊤ : SimpleGraph (Fin 3)) triangle := by
  have hA : ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v → u ≠ v := fun _ _ h => h
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · -- injectivity
    intro u v h
    have h0 := congrArg (fun q : ℝ² => q 0) h
    have h1 := congrArg (fun q : ℝ² => q 1) h
    fin_cases u <;> fin_cases v <;> simp_all [triangle]
  · -- no vertex on a non-incident edge: the third vertex fails the line equation of the
    -- opposite side
    intro u v w huv hwu hwv hw
    obtain ⟨t, ht0, ht1, h0, h1⟩ := exists_coords_of_mem_segment hw
    have huv' := hA _ _ huv
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      simp_all [triangle]
  · -- two distinct edges of $K_3$ share exactly one vertex
    intro u v x y huv hxy hne p hp
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨s, hs0, hs1, hsx, hsy⟩ := exists_coords_of_mem_segment hp1
    obtain ⟨t, ht0, ht1, htx, hty⟩ := exists_coords_of_mem_segment hp2
    have huv' := hA _ _ huv
    have hxy' := hA _ _ hxy
    fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;>
      simp [triangle] at hsx hsy htx hty huv' hxy' hne <;>
      first
        | (refine ⟨0, by decide, ?_⟩; ext i; fin_cases i <;> simp [triangle] <;> linarith)
        | (refine ⟨1, by decide, ?_⟩; ext i; fin_cases i <;> simp [triangle] <;> linarith)
        | (refine ⟨2, by decide, ?_⟩; ext i; fin_cases i <;> simp [triangle] <;> linarith)
  · -- integer edge lengths $3$, $4$, $5$
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp [triangle, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    case «0».«1» => exact ⟨4, by norm_num⟩
    case «1».«0» => exact ⟨4, by norm_num⟩
    case «0».«2» => exact ⟨3, by norm_num⟩
    case «2».«0» => exact ⟨3, by norm_num⟩
    case «1».«2» => exact ⟨5, by norm_num⟩
    case «2».«1» => exact ⟨5, by norm_num⟩
    all_goals exact absurd rfl huv.ne

end HarborthConjecture
