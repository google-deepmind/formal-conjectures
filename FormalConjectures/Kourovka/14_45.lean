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
# Problem 14.45

by U. E. Kaljulaid

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.45.
-/

@[expose] public section

namespace Kourovka.«14.45»

/-- A group is *linearly right-orderable* if it admits a linear order invariant under right
multiplication. -/
def IsRightOrderable (G : Type*) [Group G] : Prop :=
  ∃ ord : LinearOrder G, letI := ord; MulRightMono G

/--
Does there exist a (non-abelian simple) linearly right-orderable group all of whose proper
subgroups are cyclic?
-/
@[category research open, question, AMS 6 20]
theorem kourovka_14_45 :
    ∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ ¬ IsMulCommutative G ∧
      IsRightOrderable G ∧ ∀ H : Subgroup G, H ≠ ⊤ → IsCyclic H := by
  sorry

/-- The additive group of integers, written multiplicatively, is linearly right-orderable. -/
@[category test, AMS 6 20]
theorem isRightOrderable_int : IsRightOrderable (Multiplicative ℤ) := by
  let ord : LinearOrder (Multiplicative ℤ) :=
    LinearOrder.lift' Multiplicative.toAdd Multiplicative.toAdd.injective
  refine ⟨ord, ?_⟩
  let := ord
  refine ⟨?_⟩
  intro c a b h
  change Multiplicative.toAdd a ≤ Multiplicative.toAdd b at h
  change Multiplicative.toAdd (a * c) ≤ Multiplicative.toAdd (b * c)
  simpa using add_le_add_right h (Multiplicative.toAdd c)

end Kourovka.«14.45»
