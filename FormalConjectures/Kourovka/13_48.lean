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
# Problem 13.48

by I. V. Protasov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.48.
-/

@[expose] public section

namespace Kourovka.«13.48»

/-- A topological space is *irresolvable* if every two of its dense subsets have nonempty
intersection. -/
def IsIrresolvable (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, Dense A → Dense B → (A ∩ B).Nonempty

/--
(W. W. Comfort, J. van Mill). Does every non-discrete irresolvable topological group contain an
infinite subgroup of exponent $2$?
-/
@[category research open, question, AMS 20 22]
theorem kourovka_13_48 :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      ¬ DiscreteTopology G → IsIrresolvable G →
      ∃ H : Subgroup G, Infinite H ∧ Monoid.exponent H = 2 := by
  sorry

/-- A space with at most one point is irresolvable. -/
@[category test, AMS 20 22]
theorem isIrresolvable_of_subsingleton (X : Type*) [TopologicalSpace X] [Subsingleton X]
    [Nonempty X] : IsIrresolvable X := by
  intro A B hA hB
  obtain ⟨a, ha⟩ := hA.nonempty
  obtain ⟨b, hb⟩ := hB.nonempty
  exact ⟨a, ha, (Subsingleton.elim b a) ▸ hb⟩

end Kourovka.«13.48»
