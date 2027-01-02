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

public import FormalConjecturesForMathlib.Geometry.«2d»
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Planar simple graphs via straight-line drawings

This file defines planar straight-line drawings (`SimpleGraph.IsPlanarStraightLineDrawing`) and
straight-line planarity (`SimpleGraph.IsStraightLinePlanar`) for simple graphs. By Fáry's
theorem, for finite graphs this agrees with topological planarity and with Kuratowski/Wagner
excluded-minor planarity. The declaration is named `IsStraightLinePlanar`, rather than
`IsPlanar`, so that the name `SimpleGraph.IsPlanar` remains available for a definition of
planarity through Euler genus.

*References:*
- K. Fáry, *On straight-line representation of planar graphs*, Acta Sci. Math. **11** (1948),
  229–233.
- [Wikipedia, Fáry's theorem](https://en.wikipedia.org/wiki/F%C3%A1ry%27s_theorem)
-/

open Set EuclideanGeometry

namespace SimpleGraph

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
def IsStraightLinePlanar (G : SimpleGraph V) : Prop :=
  ∃ f : V → ℝ², G.IsPlanarStraightLineDrawing f

/-- The coordinates of a point of a segment are the corresponding convex combinations of the
coordinates of the endpoints. -/
lemma exists_coords_of_mem_segment {p a b : ℝ²} (h : p ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p 0 = (1 - t) * a 0 + t * b 0 ∧
      p 1 = (1 - t) * a 1 + t * b 1 := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht.1, ht.2, by simp [AffineMap.lineMap_apply]; ring,
    by simp [AffineMap.lineMap_apply]; ring⟩

/-- The $3$-$4$-$5$ right triangle is a planar straight-line drawing of $K_3$. -/
theorem isPlanarStraightLineDrawing_top_fin3 :
    (⊤ : SimpleGraph (Fin 3)).IsPlanarStraightLineDrawing
      (![!₂[0, 0], !₂[4, 0], !₂[0, 3]] : Fin 3 → ℝ²) := by
  have hA : ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v → u ≠ v := fun _ _ h => h
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    have h0 := congrArg (fun q : ℝ² => q 0) h
    have h1 := congrArg (fun q : ℝ² => q 1) h
    fin_cases u <;> fin_cases v <;> simp_all
  · intro u v w huv hwu hwv hw
    obtain ⟨t, ht0, ht1, h0, h1⟩ := exists_coords_of_mem_segment hw
    have huv' := hA _ _ huv
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
  · intro u v x y huv hxy hne p hp
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨s, hs0, hs1, hsx, hsy⟩ := exists_coords_of_mem_segment hp1
    obtain ⟨t, ht0, ht1, htx, hty⟩ := exists_coords_of_mem_segment hp2
    have huv' := hA _ _ huv
    have hxy' := hA _ _ hxy
    fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;>
      simp at hsx hsy htx hty huv' hxy' hne <;>
      first
        | (refine ⟨0, by decide, ?_⟩; ext i; fin_cases i <;> simp <;> linarith)
        | (refine ⟨1, by decide, ?_⟩; ext i; fin_cases i <;> simp <;> linarith)
        | (refine ⟨2, by decide, ?_⟩; ext i; fin_cases i <;> simp <;> linarith)

/-- $K_3$ is planar. -/
theorem isStraightLinePlanar_top_fin3 : (⊤ : SimpleGraph (Fin 3)).IsStraightLinePlanar :=
  ⟨_, isPlanarStraightLineDrawing_top_fin3⟩

end SimpleGraph
