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
# Problem 13.65

by W. J. Shi

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.65.
-/

@[expose] public section

namespace Kourovka.«13.65»

/-- A *simple $K_n$-group* is a finite simple group whose order is divisible by exactly $n$
different primes. -/
def IsSimpleKGroup (n : ℕ) (G : Type*) [Group G] : Prop :=
  Finite G ∧ IsSimpleGroup G ∧ (Nat.card G).primeFactors.card = n

/--
Is the number of finite simple $K_4$-groups finite?

Groups are counted up to isomorphism: the question asks whether there is a finite list of simple
$K_4$-groups containing a representative of every isomorphism class.
-/
@[category research open, question, AMS 20]
theorem kourovka_13_65 :
    ∃ (m : ℕ) (R : Fin m → Type) (_ : ∀ i, Group (R i)),
      (∀ i, IsSimpleKGroup 4 (R i)) ∧
      ∀ (G : Type) [Group G], IsSimpleKGroup 4 G → ∃ i, Nonempty (G ≃* R i) := by
  sorry

/-- The property of being a simple $K_n$-group is invariant under isomorphism. -/
@[category test, AMS 20]
theorem IsSimpleKGroup.of_mulEquiv {n : ℕ} {G H : Type*} [Group G] [Group H]
    (h : IsSimpleKGroup n G) (e : G ≃* H) : IsSimpleKGroup n H := by
  obtain ⟨hf, hs, hn⟩ := h
  have := hf
  have := hs
  refine ⟨Finite.of_equiv G e.toEquiv, e.symm.isSimpleGroup, ?_⟩
  rw [← Nat.card_congr e.toEquiv]
  exact hn

end Kourovka.«13.65»
