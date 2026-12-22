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
# Jørgensen's conjecture

*References:*
- L. K. Jørgensen, *Contractions to $K_8$*, J. Graph Theory 18 (1994), 431–448.
- K. Kawarabayashi, S. Norine, R. Thomas and P. Wollan, *$K_6$ minors in large $6$-connected
  graphs*, J. Combin. Theory Ser. B 129 (2018), 158–203.
- [Open Problem Garden: Jørgensen's conjecture](https://openproblemgarden.org/category/jorgensen)

A graph is *apex* if deleting some single vertex makes it planar. Jørgensen conjectured that
every $6$-connected graph with no $K_6$ minor is apex. The conjecture is known for all
sufficiently large graphs (Kawarabayashi, Norine, Thomas and Wollan) and has been checked for
small orders, but it is open in general.

Planarity is expressed through straight-line drawings, which is equivalent to the usual
topological notion for finite graphs by Fáry's theorem. A $K_6$ minor is expressed by a model:
six pairwise disjoint nonempty connected *branch sets* such that any two of them are joined by
an edge.
-/

@[expose] public section

open Set EuclideanGeometry

namespace JorgensenConjecture

open SimpleGraph

variable {V : Type*}

/--
A *planar straight-line drawing* of a graph $G$ is an injective placement $f$ of its vertices in
the plane $\mathbb{R}^2$ such that:
* no vertex lies on an edge that is not incident to it, and
* any two distinct edges meet only at a vertex they share (in particular, edges with no common
  vertex are disjoint).
-/
@[category API, AMS 5]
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
@[category API, AMS 5]
def IsPlanar (G : SimpleGraph V) : Prop :=
  ∃ f : V → ℝ², IsPlanarStraightLineDrawing G f

/-- A graph is *apex* if deleting some vertex leaves a planar graph. -/
@[category API, AMS 5]
def IsApex (G : SimpleGraph V) : Prop :=
  ∃ v : V, IsPlanar (G.induce ({v}ᶜ : Set V))

/--
A *model* of a $K_n$ minor in $G$ is a family of $n$ pairwise disjoint, nonempty, connected
branch sets such that any two distinct branch sets are joined by an edge of $G$.
-/
@[category API, AMS 5]
def IsCompleteMinorModel (G : SimpleGraph V) {n : ℕ} (B : Fin n → Set V) : Prop :=
  (∀ i, (B i).Nonempty) ∧
  (∀ i, (G.induce (B i)).Connected) ∧
  (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
  (∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)

/-- $G$ has a $K_n$ minor if it has a model of a $K_n$ minor. -/
@[category API, AMS 5]
def HasCompleteMinor (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ B : Fin n → Set V, IsCompleteMinorModel G B

/--
**Jørgensen's conjecture.** Every $6$-connected graph with no $K_6$ minor is apex.
-/
@[category research open, AMS 5]
theorem jorgensen_conjecture [Fintype V] (G : SimpleGraph V) (hG : IsKConnected G 6)
    (hminor : ¬ HasCompleteMinor G 6) : IsApex G := by
  sorry

/-! ### Basic properties -/

/-- A subgraph inherits a planar straight-line drawing of the graph. -/
@[category API, AMS 5]
theorem IsPlanarStraightLineDrawing.mono {G H : SimpleGraph V} {f : V → ℝ²} (hHG : H ≤ G)
    (hf : IsPlanarStraightLineDrawing G f) : IsPlanarStraightLineDrawing H f :=
  ⟨hf.1, fun _ _ _ h => hf.2.1 (hHG h), fun _ _ _ _ h₁ h₂ => hf.2.2 (hHG h₁) (hHG h₂)⟩

/-- Planarity passes to subgraphs. -/
@[category API, AMS 5]
theorem IsPlanar.mono {G H : SimpleGraph V} (hHG : H ≤ G) (hG : IsPlanar G) : IsPlanar H :=
  let ⟨f, hf⟩ := hG; ⟨f, hf.mono hHG⟩

/-- The branch sets of a $K_n$ minor model contain at least $n$ distinct vertices, so a graph
with a $K_n$ minor has at least $n$ vertices. -/
@[category API, AMS 5]
theorem card_le_of_hasCompleteMinor [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (h : HasCompleteMinor G n) : n ≤ Fintype.card V := by
  obtain ⟨B, hne, -, hdisj, -⟩ := h
  choose g hg using hne
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne'
    exact Set.disjoint_left.mp (hdisj i j hne') (hg i) (hij ▸ hg j)
  simpa using Fintype.card_le_of_injective g hinj

/-- A graph on fewer than $n$ vertices has no $K_n$ minor. -/
@[category API, AMS 5]
theorem not_hasCompleteMinor_of_card_lt [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (h : Fintype.card V < n) : ¬ HasCompleteMinor G n :=
  fun hm => absurd (card_le_of_hasCompleteMinor hm) (not_le.mpr h)

/-- Every planar graph is apex, as long as it has a vertex: the restriction of a planar
straight-line drawing to the remaining vertices is again a planar straight-line drawing. -/
@[category API, AMS 5]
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

/-! ### Sanity checks -/

/-- Any injective placement of the vertices is a planar straight-line drawing of the edgeless
graph, since there are no edges to check. -/
@[category test, AMS 5]
theorem isPlanar_bot (f : V → ℝ²) (hf : Function.Injective f) : IsPlanar (⊥ : SimpleGraph V) :=
  ⟨f, hf, fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩

/-- The edgeless graph on three vertices is planar. -/
@[category test, AMS 5]
theorem isPlanar_bot_fin_three : IsPlanar (⊥ : SimpleGraph (Fin 3)) :=
  isPlanar_bot (fun i => !₂[(i.val : ℝ), 0]) (by
    intro i j h
    have := congrArg (fun q : ℝ² => q 0) h
    exact Fin.ext (by simpa using this))

/-- The edgeless graph on three vertices is apex. -/
@[category test, AMS 5]
theorem isApex_bot_fin_three : IsApex (⊥ : SimpleGraph (Fin 3)) :=
  isPlanar_bot_fin_three.isApex

/-- $K_6$ has a $K_6$ minor, with singleton branch sets. -/
@[category test, AMS 5]
theorem hasCompleteMinor_completeGraph_fin_six : HasCompleteMinor (⊤ : SimpleGraph (Fin 6)) 6 := by
  refine ⟨fun i => {i}, fun i => Set.singleton_nonempty i, fun i => ?_, fun i j hij => ?_,
    fun i j hij => ⟨i, rfl, j, rfl, hij⟩⟩
  · exact SimpleGraph.Connected.of_subsingleton
  · exact Set.disjoint_singleton.mpr hij

/-- $K_5$ has no $K_6$ minor. -/
@[category test, AMS 5]
theorem not_hasCompleteMinor_completeGraph_fin_five :
    ¬ HasCompleteMinor (⊤ : SimpleGraph (Fin 5)) 6 :=
  not_hasCompleteMinor_of_card_lt (by simp)

end JorgensenConjecture
