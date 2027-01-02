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
# Problem 16.94

by V. Tolstykh

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.94.
-/

@[expose] public section

namespace Kourovka.«16.94»

/--
Let $V$ be an infinite-dimensional vector space over a division ring $D$. Is every element of
$\operatorname{GL}(V)$ a commutator, that is, is the commutator width of
$\operatorname{GL}(V)$ equal to one?

It is known that $\operatorname{GL}(V)$ is perfect and has finite commutator width. The inverse
of a commutator is again a commutator, and the identity is a commutator.
-/
@[category research open, question, AMS 16 20]
theorem kourovka_16_94 :
    ∀ (D : Type) [DivisionRing D] (V : Type) [AddCommGroup V] [Module D V],
      ¬ Module.Finite D V →
      ∀ g : V ≃ₗ[D] V, ∃ a b : V ≃ₗ[D] V, g = a * b * a⁻¹ * b⁻¹ := by
  sorry

/-- The identity of any group is a commutator. -/
@[category test, AMS 20]
theorem one_eq_commutator (G : Type*) [Group G] :
    ∃ a b : G, (1 : G) = a * b * a⁻¹ * b⁻¹ := by
  exact ⟨1, 1, by simp⟩

end Kourovka.«16.94»
