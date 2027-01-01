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

public import Mathlib.Topology.Connected.Basic

@[expose] public section

/-- A preconnected set that meets both a set and its complement meets its frontier. -/
theorem IsPreconnected.inter_frontier_nonempty {X : Type*} [TopologicalSpace X] {L s : Set X}
    (hL : IsPreconnected L) (h1 : (L ∩ s).Nonempty) (h2 : (L ∩ sᶜ).Nonempty) :
    (L ∩ frontier s).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsub : L ⊆ interior s ∪ interior sᶜ := by
    intro x hx
    by_contra hx'
    have hxf : x ∈ frontier s := by
      rw [frontier, Set.mem_sdiff]
      exact ⟨by_contra fun h => hx' (Or.inr (by rwa [interior_compl])), fun h => hx' (Or.inl h)⟩
    have : x ∈ L ∩ frontier s := ⟨hx, hxf⟩
    rw [hne] at this
    exact this
  have hdisj : Disjoint (interior s) (interior sᶜ) :=
    Set.disjoint_left.2 fun x hx hx' => (interior_subset hx') (interior_subset hx)
  rcases hL.subset_or_subset isOpen_interior isOpen_interior hdisj hsub with h | h
  · obtain ⟨x, hxL, hxs⟩ := h2
    exact hxs (interior_subset (h hxL))
  · obtain ⟨x, hxL, hxs⟩ := h1
    exact (interior_subset (h hxL)) hxs
