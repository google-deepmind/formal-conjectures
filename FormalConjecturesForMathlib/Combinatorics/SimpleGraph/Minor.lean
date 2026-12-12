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

@[expose] public section

/-!
# Graph minors

This file defines graph minors via the standard branch-set model: a simple graph `H` is a
**minor** of a simple graph `G` (`H.IsMinor G`) if there exists a family of pairwise disjoint
nonempty connected induced subgraphs (branch sets) of `G`, indexed by the vertices of `H`, such
that every edge of `H` is witnessed by at least one edge of `G` between the corresponding branch
sets.

## References

* R. Diestel, *Graph Theory*, Section 1.7 (Minors).
-/

namespace SimpleGraph

variable {V W : Type*}

/-- A **minor model** (family of branch sets) of `H` in `G`: a family `B : W → Set V` of pairwise
disjoint sets of vertices of `G`, each inducing a connected subgraph of `G`, such that adjacent
vertices in `H` have at least one edge of `G` between their branch sets. -/
structure IsMinorModel (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) : Prop where
  /-- Each branch set induces a (nonempty) connected subgraph of `G`. -/
  connected : ∀ w, (G.induce (B w)).Connected
  /-- Distinct branch sets are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun w₁ w₂ => Disjoint (B w₁) (B w₂)
  /-- Every edge of `H` is witnessed by an edge of `G` between the corresponding branch sets. -/
  adj : ∀ ⦃w₁ w₂⦄, H.Adj w₁ w₂ → ∃ u ∈ B w₁, ∃ v ∈ B w₂, G.Adj u v

/-- `H` is a **minor** of `G` if `G` admits a minor model of `H`. -/
def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, IsMinorModel H G B

/-- Every branch set in a minor model is nonempty. -/
lemma IsMinorModel.nonempty {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsMinorModel H G B) (w : W) : (B w).Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := (h.connected w).nonempty
  exact ⟨v, hv⟩

/-- Every graph is a minor of itself. -/
theorem isMinor_refl (G : SimpleGraph V) : G.IsMinor G := by
  refine ⟨fun v => {v}, ?_, fun u v huv => Set.disjoint_singleton.mpr huv,
    fun u v huv => ⟨u, Set.mem_singleton u, v, Set.mem_singleton v, huv⟩⟩
  intro v
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  cases Set.mem_singleton_iff.mp ha
  cases Set.mem_singleton_iff.mp hb
  exact Reachable.refl _

/-- Any graph that embeds into `G` is a minor of `G`. -/
theorem IsMinor.of_embedding {H : SimpleGraph W} {G : SimpleGraph V} (e : H ↪g G) :
    H.IsMinor G := by
  refine ⟨fun w => {e w}, ?_, fun w₁ w₂ hne => Set.disjoint_singleton.mpr (e.injective.ne hne),
    fun w₁ w₂ hadj => ⟨e w₁, Set.mem_singleton _, e w₂, Set.mem_singleton _,
      e.map_rel_iff.mpr hadj⟩⟩
  intro w
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  cases Set.mem_singleton_iff.mp ha
  cases Set.mem_singleton_iff.mp hb
  exact Reachable.refl _

/-- Every spanning subgraph of `G` is a minor of `G`. -/
theorem IsMinor.of_le {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) : G₁.IsMinor G₂ := by
  refine ⟨fun v => {v}, ?_, fun u v huv => Set.disjoint_singleton.mpr huv,
    fun u v huv => ⟨u, Set.mem_singleton u, v, Set.mem_singleton v, h huv⟩⟩
  intro v
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  cases Set.mem_singleton_iff.mp ha
  cases Set.mem_singleton_iff.mp hb
  exact Reachable.refl _

end SimpleGraph
