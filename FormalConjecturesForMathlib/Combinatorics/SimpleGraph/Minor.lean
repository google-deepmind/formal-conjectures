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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Graph minors

This file defines minor models (`SimpleGraph.IsMinorModel`) and the graph minor relation
(`SimpleGraph.IsMinor`), together with basic properties.
-/

namespace SimpleGraph

variable {V W : Type*}

/-- A *minor model* of `H` in `G` is a family of pairwise disjoint, nonempty, connected
branch sets `B : W → Set V` such that whenever `H.Adj w w'`, some edge of `G` joins
`B w` to `B w'`. -/
structure IsMinorModel (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) : Prop where
  nonempty : ∀ w, (B w).Nonempty
  connected : ∀ w, (G.induce (B w)).Connected
  disjoint : ∀ w w', w ≠ w' → Disjoint (B w) (B w')
  adj : ∀ w w', H.Adj w w' → ∃ u ∈ B w, ∃ v ∈ B w', G.Adj u v

/-- `H` is a **minor** of `G` if it has a minor model in `G`. -/
def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, IsMinorModel H G B

/-- The singleton branch sets form a minor model of `G` in itself. -/
theorem isMinorModel_singleton (G : SimpleGraph V) :
    IsMinorModel G G (fun v => {v}) where
  nonempty v := Set.singleton_nonempty v
  connected _ := SimpleGraph.Connected.of_subsingleton
  disjoint _ _ hvw := Set.disjoint_singleton.mpr hvw
  adj v w h := ⟨v, Set.mem_singleton v, w, Set.mem_singleton w, h⟩

/-- Every graph is a minor of itself. -/
theorem IsMinor.refl (G : SimpleGraph V) : G.IsMinor G :=
  ⟨_, isMinorModel_singleton G⟩

/-- A minor model stays a minor model if the host graph grows. -/
theorem IsMinorModel.mono_right {H : SimpleGraph W} {G G' : SimpleGraph V} {B : W → Set V}
    (hG : G ≤ G') (hB : IsMinorModel H G B) : IsMinorModel H G' B where
  nonempty := hB.nonempty
  connected w := (hB.connected w).mono fun _ _ h => hG h
  disjoint := hB.disjoint
  adj w w' h := let ⟨u, hu, v, hv, huv⟩ := hB.adj w w' h; ⟨u, hu, v, hv, hG huv⟩

/-- If `H` is a minor of `G`, then `|W| ≤ |V|`. -/
theorem card_le_of_isMinor [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : H.IsMinor G) : Fintype.card W ≤ Fintype.card V := by
  obtain ⟨B, hB⟩ := h
  choose g hg using hB.nonempty
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint i j hne) (hg i) (hij ▸ hg j)
  exact Fintype.card_le_of_injective g hinj

/-- If `|V| < |W|`, then `H` is not a minor of `G`. -/
theorem not_isMinor_of_card_lt [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : Fintype.card V < Fintype.card W) : ¬ H.IsMinor G :=
  fun hm => absurd (card_le_of_isMinor hm) (not_le.mpr h)

end SimpleGraph
