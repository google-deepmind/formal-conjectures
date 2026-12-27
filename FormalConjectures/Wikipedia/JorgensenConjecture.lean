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
  [arXiv:1203.2192](https://arxiv.org/abs/1203.2192)
- [Open Problem Garden: Jørgensen's conjecture](https://openproblemgarden.org/category/jorgensen)

A graph is *apex* if deleting some single vertex makes it planar. Jørgensen conjectured that
every $6$-connected graph with no $K_6$ minor is apex. The conjecture is known for all
sufficiently large graphs (Kawarabayashi, Norine, Thomas and Wollan) and has been checked for
small orders, but it is open in general.

Planarity is expressed through straight-line drawings (`SimpleGraph.IsStraightLinePlanar`),
which is equivalent to the usual topological notion for finite graphs by Fáry's theorem. A $K_6$
minor is expressed via the branch-set minor predicate `SimpleGraph.HasMinor`, defined locally
below with the same branch-set conditions as `SimpleGraph.IsMinor` from #5196.
-/

@[expose] public section

open EuclideanGeometry

/- ### Minor models

These are the branch-set definitions of graph minors, kept local to this file under the names
`IsBranchSetModel` and `HasMinor` so that this pull request does not add
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Minor.lean`. That shared module, with
`SimpleGraph.IsMinorModel` and `SimpleGraph.IsMinor`, is introduced by #5196. Once #5196 is
merged, these local declarations can be replaced by the shared ones. -/

namespace SimpleGraph

variable {V W : Type*}

variable {V W : Type*}

/-- A *minor model* of `H` in `G` is a family of pairwise disjoint, nonempty, connected
branch sets `B : W → Set V` such that whenever `H.Adj w w'`, some edge of `G` joins
`B w` to `B w'`. -/
structure IsBranchSetModel (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) : Prop where
  nonempty : ∀ w, (B w).Nonempty
  connected : ∀ w, (G.induce (B w)).Connected
  disjoint : ∀ w w', w ≠ w' → Disjoint (B w) (B w')
  adj : ∀ w w', H.Adj w w' → ∃ u ∈ B w, ∃ v ∈ B w', G.Adj u v

/-- `H` is a **minor** of `G` if it has a minor model in `G`. -/
def HasMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, IsBranchSetModel H G B

/-- The singleton branch sets form a minor model of `G` in itself. -/
@[category test, AMS 5]
theorem isBranchSetModel_singleton (G : SimpleGraph V) :
    IsBranchSetModel G G (fun v => {v}) where
  nonempty v := Set.singleton_nonempty v
  connected _ := SimpleGraph.Connected.of_subsingleton
  disjoint _ _ hvw := Set.disjoint_singleton.mpr hvw
  adj v w h := ⟨v, Set.mem_singleton v, w, Set.mem_singleton w, h⟩

/-- Every graph is a minor of itself. -/
@[category test, AMS 5]
theorem HasMinor.refl (G : SimpleGraph V) : G.HasMinor G :=
  ⟨_, isBranchSetModel_singleton G⟩

/-- A minor model stays a minor model if the host graph grows. -/
@[category test, AMS 5]
theorem IsBranchSetModel.mono_right {H : SimpleGraph W} {G G' : SimpleGraph V} {B : W → Set V}
    (hG : G ≤ G') (hB : IsBranchSetModel H G B) : IsBranchSetModel H G' B where
  nonempty := hB.nonempty
  connected w := (hB.connected w).mono fun _ _ h => hG h
  disjoint := hB.disjoint
  adj w w' h := let ⟨u, hu, v, hv, huv⟩ := hB.adj w w' h; ⟨u, hu, v, hv, hG huv⟩

/-- If `H` is a minor of `G`, then `|W| ≤ |V|`. -/
@[category test, AMS 5]
theorem card_le_of_hasMinor [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : H.HasMinor G) : Fintype.card W ≤ Fintype.card V := by
  obtain ⟨B, hB⟩ := h
  choose g hg using hB.nonempty
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint i j hne) (hg i) (hij ▸ hg j)
  exact Fintype.card_le_of_injective g hinj

/-- If `|V| < |W|`, then `H` is not a minor of `G`. -/
@[category test, AMS 5]
theorem not_hasMinor_of_card_lt [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : Fintype.card V < Fintype.card W) : ¬ H.HasMinor G :=
  fun hm => absurd (card_le_of_hasMinor hm) (not_le.mpr h)

end SimpleGraph

/- ### Apex graphs -/

namespace SimpleGraph

variable {V : Type*}

/-- A graph is *apex* if deleting some vertex leaves a planar graph. -/
def IsApex (G : SimpleGraph V) : Prop :=
  ∃ v : V, IsStraightLinePlanar (G.induce ({v}ᶜ : Set V))

/-- A subgraph inherits a planar straight-line drawing of the graph. -/
@[category test, AMS 5]
theorem IsPlanarStraightLineDrawing.mono {G H : SimpleGraph V} {f : V → ℝ²} (hHG : H ≤ G)
    (hf : IsPlanarStraightLineDrawing G f) : IsPlanarStraightLineDrawing H f :=
  ⟨hf.1, fun _ _ _ h => hf.2.1 (hHG h), fun _ _ _ _ h₁ h₂ => hf.2.2 (hHG h₁) (hHG h₂)⟩

/-- Planarity passes to subgraphs. -/
@[category test, AMS 5]
theorem IsStraightLinePlanar.mono {G H : SimpleGraph V} (hHG : H ≤ G)
    (hG : IsStraightLinePlanar G) : IsStraightLinePlanar H :=
  let ⟨f, hf⟩ := hG; ⟨f, hf.mono hHG⟩

/-- Every planar graph is apex, as long as it has a vertex: the restriction of a planar
straight-line drawing to the remaining vertices is again a planar straight-line drawing. -/
@[category test, AMS 5]
theorem IsStraightLinePlanar.isApex [Nonempty V] {G : SimpleGraph V}
    (hG : IsStraightLinePlanar G) : IsApex G := by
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
@[category test, AMS 5]
theorem isStraightLinePlanar_bot (f : V → ℝ²) (hf : Function.Injective f) :
    IsStraightLinePlanar (⊥ : SimpleGraph V) :=
  ⟨f, hf, fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩

end SimpleGraph

namespace JorgensenConjecture

open SimpleGraph

/--
**Jørgensen's conjecture.** Every $6$-connected graph with no $K_6$ minor is apex.
-/
@[category research open, AMS 5]
theorem jorgensen_conjecture {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : IsKConnected G 6)
    (hminor : ¬ (⊤ : SimpleGraph (Fin 6)).HasMinor G) : G.IsApex := by
  sorry

/- ### Sanity checks -/

/-- The edgeless graph on three vertices is planar. -/
@[category test, AMS 5]
theorem isStraightLinePlanar_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).IsStraightLinePlanar :=
  isStraightLinePlanar_bot (fun i => !₂[(i.val : ℝ), 0]) (by
    intro i j h
    have := congrArg (fun q : ℝ² => q 0) h
    exact Fin.ext (by simpa using this))

/-- The edgeless graph on three vertices is apex. -/
@[category test, AMS 5]
theorem isApex_bot_fin_three : (⊥ : SimpleGraph (Fin 3)).IsApex :=
  isStraightLinePlanar_bot_fin_three.isApex

/-- $K_6$ has a $K_6$ minor, with singleton branch sets. -/
@[category test, AMS 5]
theorem hasMinor_completeGraph_fin_six :
    (⊤ : SimpleGraph (Fin 6)).HasMinor (⊤ : SimpleGraph (Fin 6)) :=
  HasMinor.refl _

/-- $K_5$ has no $K_6$ minor. -/
@[category test, AMS 5]
theorem not_hasMinor_completeGraph_fin_five :
    ¬ (⊤ : SimpleGraph (Fin 6)).HasMinor (⊤ : SimpleGraph (Fin 5)) :=
  not_hasMinor_of_card_lt (by simp)

end JorgensenConjecture
