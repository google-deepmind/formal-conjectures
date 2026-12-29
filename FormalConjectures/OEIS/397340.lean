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
# OEIS A397340

Lexicographically earliest sequence of distinct squarefree composite numbers,
such that for any prime $p$, any run of consecutive multiples of $p$ has length exactly 2.

It is conjectured that $a(n+1)$ is never coprime to $a(n)$ for all $n \ge 0$.

*References:*
- [OEIS A397340](https://oeis.org/A397340)
-/

@[expose] public section

namespace OeisA397340

/-- A natural number $m$ is squarefree composite if $m > 1$, $m$ is not prime, and $m$ is squarefree. -/
def IsSquarefreeComposite (m : ℕ) : Prop :=
  1 < m ∧ ¬ Nat.Prime m ∧ Squarefree m

/-- A natural number $x$ is a valid choice for the $n$-th element $a(n)$ given the sequence $a$ up to $n-1$. -/
def ValidNext (a : ℕ → ℕ) (n : ℕ) (x : ℕ) : Prop :=
  IsSquarefreeComposite x ∧
  (∀ k < n, a k ≠ x) ∧
  (n > 0 → ∀ p : ℕ, Nat.Prime p →
    (p ∣ a (n - 1) ∧ (n = 1 ∨ ¬ p ∣ a (n - 2)) → p ∣ x) ∧
    (p ∣ a (n - 1) ∧ 2 ≤ n ∧ p ∣ a (n - 2) → ¬ p ∣ x))

/-- Sequence A397340 is the lexicographically earliest sequence satisfying the run condition. -/
def IsSequence (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ValidNext a n (a n) ∧ ∀ x : ℕ, ValidNext a n x → a n ≤ x

/-- Consecutive terms of OEIS A397340 are never coprime. -/
@[category research open, AMS 11]
theorem oeis_A397340_consecutive_not_coprime (a : ℕ → ℕ) (ha : IsSequence a) (n : ℕ) :
    ¬ Nat.Coprime (a n) (a (n + 1)) := by
  sorry

end OeisA397340
