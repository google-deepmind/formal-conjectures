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
# OEIS A387232

OEIS sequence A387232 is the lexicographically earliest infinite sequence of distinct positive numbers
such that $a(2n) > a(2n-1)$ and $a(2n) > a(2n+1)$ and all neighboring terms are coprime.

It is conjectured that this sequence is a permutation of the positive integers, i.e., it is surjective
onto $\mathbb{N}_{\ge 1}$.

*References:*
- [OEIS A387232](https://oeis.org/A387232)
-/

@[expose] public section

namespace OeisA387232

/-- A sequence $s : \mathbb{N} \to \mathbb{N}$ of positive integers (1-indexed) is valid if all terms are
positive, distinct, neighboring terms are coprime, and $s(2n) > s(2n-1)$ and $s(2n) > s(2n+1)$ for all $n \ge 1$. -/
def ValidSeq (s : ℕ → ℕ) : Prop :=
  (∀ n ≥ 1, s n > 0) ∧
  (∀ i ≥ 1, ∀ j ≥ 1, s i = s j → i = j) ∧
  (∀ n ≥ 1, Nat.Coprime (s n) (s (n + 1))) ∧
  (∀ n ≥ 1, s (2 * n) > s (2 * n - 1) ∧ s (2 * n) > s (2 * n + 1))

/-- A valid sequence $a$ is lexicographically earliest if at each step $n \ge 1$, $a(n)$ is the smallest
positive integer choice that can be extended to a valid infinite sequence with matching prefix. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  ValidSeq a ∧
  ∀ n ≥ 1, ∀ x > 0,
    (∃ s : ℕ → ℕ, ValidSeq s ∧ (∀ i, 1 ≤ i → i < n → s i = a i) ∧ s n = x) →
    a n ≤ x

/-- OEIS A387232 is conjectured to be a permutation of positive integers, meaning any such lexicographically
earliest valid sequence is surjective onto $\mathbb{N}_{\ge 1}$. -/
@[category research open, AMS 11]
theorem oeis_A387232_surjective :
    ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ k ≥ 1, ∃ n ≥ 1, a n = k := by
  sorry

end OeisA387232
