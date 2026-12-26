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
# Problem 15.69

by A. Yu. Olshanskii

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.69.
-/

@[expose] public section

namespace Kourovka.«15.69»

/--
Is it true that every hyperbolic group has a free normal subgroup with the factor-group of
finite exponent?

The free normal subgroup may have arbitrary rank, and may be trivial. The quotient $G/N$ has
finite exponent if and only if there is $m > 0$ such that $g^m \in N$ for every $g \in G$.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_69 :
    ∀ (G : Type) [Group G], Group.IsHyperbolic G →
      ∃ N : Subgroup G, N.Normal ∧ IsFreeGroup N ∧
        ∃ m : ℕ, 0 < m ∧ ∀ g : G, g ^ m ∈ N := by
  sorry

/-- The condition that a fixed positive power of every element lies in a normal subgroup $N$
is equivalent to the quotient $G/N$ having finite exponent. -/
@[category API, AMS 20]
theorem exists_pow_mem_iff_exponentExists {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    (∃ m : ℕ, 0 < m ∧ ∀ g : G, g ^ m ∈ N) ↔ Monoid.ExponentExists (G ⧸ N) := by
  unfold Monoid.ExponentExists
  refine exists_congr fun m => and_congr_right fun _ => ?_
  constructor
  · intro h x
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact h g
  · intro h g
    have hg := h (QuotientGroup.mk g)
    rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hg

/-- A free group itself has a free normal subgroup with quotient of finite exponent. -/
@[category test, AMS 20]
theorem freeGroup_has_free_normal_subgroup (n : ℕ) :
    ∃ N : Subgroup (FreeGroup (Fin n)), N.Normal ∧ IsFreeGroup N ∧
      ∃ m : ℕ, 0 < m ∧ ∀ g : FreeGroup (Fin n), g ^ m ∈ N := by
  refine ⟨⊤, inferInstance, ?_, 1, Nat.one_pos, ?_⟩
  · exact IsFreeGroup.ofMulEquiv Subgroup.topEquiv.symm
  · intro g
    trivial

end Kourovka.«15.69»
