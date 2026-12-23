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
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Planar simple graphs via straight-line drawings

This file defines planar straight-line drawings (`SimpleGraph.IsPlanarStraightLineDrawing`) and
planarity (`SimpleGraph.IsPlanar`) for simple graphs. By Fáry's theorem, for finite graphs this
agrees with topological planarity and with Kuratowski/Wagner excluded-minor planarity.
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
def IsPlanar (G : SimpleGraph V) : Prop :=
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
theorem isPlanar_top_fin3 : (⊤ : SimpleGraph (Fin 3)).IsPlanar :=
  ⟨_, isPlanarStraightLineDrawing_top_fin3⟩


/-- A graph is *apex* if deleting some vertex leaves a planar graph. -/
def IsApex (G : SimpleGraph V) : Prop :=
  ∃ v : V, IsPlanar (G.induce ({v}ᶜ : Set V))

/-- A subgraph inherits a planar straight-line drawing of the graph. -/
theorem IsPlanarStraightLineDrawing.mono {G H : SimpleGraph V} {f : V → ℝ²} (hHG : H ≤ G)
    (hf : IsPlanarStraightLineDrawing G f) : IsPlanarStraightLineDrawing H f :=
  ⟨hf.1, fun _ _ _ h => hf.2.1 (hHG h), fun _ _ _ _ h₁ h₂ => hf.2.2 (hHG h₁) (hHG h₂)⟩

/-- Planarity passes to subgraphs. -/
theorem IsPlanar.mono {G H : SimpleGraph V} (hHG : H ≤ G) (hG : IsPlanar G) : IsPlanar H :=
  let ⟨f, hf⟩ := hG; ⟨f, hf.mono hHG⟩

/-- Every planar graph is apex, as long as it has a vertex: the restriction of a planar
straight-line drawing to the remaining vertices is again a planar straight-line drawing. -/
theorem IsPlanar.isApex [Nonempty V] {G : SimpleGraph V} (hG : IsPlanar G) : IsApex G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨f, hinj, hvert, hedge⟩ := hG
  refine ⟨v, fun x : ↥(({v}ᶜ : Set V)) => f x.1, hinj.comp Subtype.val_injective, ?_, ?_⟩
  · intro u w x huw hxu hxw hx
    exact hvert huw (fun h => hxu (Subtype.ext h)) (fun h => hxw (Subtype.ext h)) hx
  · intro u w x y huw hxy hne p hp
    have hne' : s(u.1, w.1) ≠ s(x.1, y.1) := by
      intro h
      apply hne
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
    obtain ⟨z, hz, hzp⟩ := hedge huw hxy hne' hp
    have hz1 : z = u.1 ∨ z = w.1 := by simpa using hz.1
    have hz2 : z = x.1 ∨ z = y.1 := by simpa using hz.2
    have hzv : z ≠ v := by
      rcases hz1 with h | h
      · rw [h]; exact u.2
      · rw [h]; exact w.2
    refine ⟨⟨z, hzv⟩, ⟨?_, ?_⟩, hzp⟩
    · rcases hz1 with h | h
      · left; exact Subtype.ext h
      · right; exact Subtype.ext h
    · rcases hz2 with h | h
      · left; exact Subtype.ext h
      · right; exact Subtype.ext h

/-- Any injective placement of the vertices is a planar straight-line drawing of the edgeless
graph, since there are no edges to check. -/
theorem isPlanar_bot (f : V → ℝ²) (hf : Function.Injective f) : IsPlanar (⊥ : SimpleGraph V) :=
  ⟨f, hf, fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩

end SimpleGraph
