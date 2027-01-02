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
# OEIS A360519

Let $C$ consist of $1$ and all positive integers with at least two distinct prime factors.
The sequence starts with $a(1) = 1$ and $a(2) = 6$. Each later term is the smallest unused
positive integer that shares a prime factor with the preceding term, shares no prime factor with
the term before that, and has a prime factor that does not divide the preceding term.
It is conjectured that the sequence enumerates each element of $C$ exactly once.

*References:*
- [OEIS A360519](https://oeis.org/A360519)
-/

@[expose] public section

namespace OeisA360519

/-- The number $1$ together with positive integers having at least two distinct prime factors. -/
def C : Set ℕ := {m | m = 1 ∨ (0 < m ∧ 2 ≤ m.primeFactors.card)}

/-- The greedy characterization of A360519. -/
def IsGreedy (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 6 ∧ ∀ n : ℕ, 2 < n →
    IsLeast {m : ℕ | 0 < m ∧ (∀ j : ℕ, 1 ≤ j → j < n → a j ≠ m) ∧
      (¬ Disjoint m.primeFactors (a (n - 1)).primeFactors) ∧
      Disjoint m.primeFactors (a (n - 2)).primeFactors ∧
      ¬ m.primeFactors ⊆ (a (n - 1)).primeFactors} (a n)

/-- The greedy sequence is a bijection from the positive integers onto $C$. -/
@[category research open, AMS 5 11]
theorem greedy_bijection :
    ∃ a : ℕ → ℕ, IsGreedy a ∧ Set.BijOn a (Set.Ici 1) C := by
  sorry

/-- One belongs to $C$. -/
@[category test, AMS 11]
theorem one_mem_C : 1 ∈ C := Or.inl rfl

end OeisA360519
