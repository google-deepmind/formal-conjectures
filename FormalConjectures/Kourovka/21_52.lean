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
# Problem 21.52

by I. B. Gorshkov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.52.
-/

@[expose] public section

namespace Kourovka.«21.52»

/--
(I. B. Gorshkov). Let $L$ be a finite non-abelian simple group, and let $D$ be a conjugacy class
of involutions in $L$. Consider the complete graph $\Gamma$ with vertex set $D$. Define an
equivalence relation $\sim$ (graph colouring) on the set of edges as follows:
$(a, b) \sim (c, d)$ if and only if $|ab| = |cd|$. An automorphism of the coloured graph $\Gamma$
is a permutation $\tau \in S_D$ such that $(a, b) \sim (a\tau, b\tau)$ for every edge $(a, b)$.
Is it true that the automorphism group of $\Gamma$ is a subgroup of $\operatorname{Aut}(L)$?

The last sentence is read as: every automorphism of the coloured graph is induced by an
automorphism of $L$.
-/
@[category research open, question, AMS 20]
theorem kourovka_21_52 (L : Type) [Group L] [Finite L] [IsSimpleGroup L]
    (hL : ¬ IsMulCommutative L) (D : Set L) (hD : ∃ d ∈ D, d * d = 1 ∧ d ≠ 1)
    (hclass : ∀ x ∈ D, ∀ y, y ∈ D ↔ IsConj x y) :
    ∀ τ : Equiv.Perm D, (∀ a b : D, a ≠ b → orderOf ((a : L) * b) = orderOf ((τ a : L) * τ b)) →
      ∃ φ : MulAut L, ∀ a : D, φ a = τ a := by
  sorry

/-- The product of two involutions and the product in reverse order have the same order. -/
@[category test, AMS 20]
theorem orderOf_mul_comm_of_involutions {L : Type*} [Group L] {a b : L} (ha : a * a = 1)
    (hb : b * b = 1) : orderOf (a * b) = orderOf (b * a) := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have h : (a * b)⁻¹ = b * a := by rw [mul_inv_rev, ha', hb']
  rw [← h, orderOf_inv]

end Kourovka.«21.52»
