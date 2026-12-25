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
# Odd numbers as sums $a + b$ with $a^2 + b^2$ prime

OEIS A036468 counts, for each $n \ge 1$, the number of representations of the odd number
$2n + 1$ as $a + b$ with $0 < a < b$ such that $a^2 + b^2$ is prime. Zhang Ming-Zhi asked
whether this count is always positive, i.e. whether every odd integer $m > 1$ can be written
as $m = a + b$ with $0 < a < b$ and $a^2 + b^2$ prime. The question is listed as an open
problem by Guy at the end of Section C1, and it has been checked for all $n < 10^7$.

*References:*
- [A036468](https://oeis.org/A036468)
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004, Section C1.
-/

@[expose] public section

namespace OeisA36468

/-- $3 = 1 + 2$ and $1^2 + 2^2 = 5$ is prime. -/
@[category test, AMS 11]
theorem three_repr : ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = 3 ∧ Nat.Prime (a ^ 2 + b ^ 2) :=
  ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- $5 = 2 + 3$ and $2^2 + 3^2 = 13$ is prime. -/
@[category test, AMS 11]
theorem five_repr : ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = 5 ∧ Nat.Prime (a ^ 2 + b ^ 2) :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- $7 = 1 + 6$ and $1^2 + 6^2 = 37$ is prime. -/
@[category test, AMS 11]
theorem seven_repr : ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = 7 ∧ Nat.Prime (a ^ 2 + b ^ 2) :=
  ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- $9 = 2 + 7$ and $2^2 + 7^2 = 53$ is prime. -/
@[category test, AMS 11]
theorem nine_repr : ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = 9 ∧ Nat.Prime (a ^ 2 + b ^ 2) :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- $11 = 1 + 10$ and $1^2 + 10^2 = 101$ is prime. -/
@[category test, AMS 11]
theorem eleven_repr : ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = 11 ∧ Nat.Prime (a ^ 2 + b ^ 2) :=
  ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- $2^2 + 5^2 = 29$ is prime, giving the representation $7 = 2 + 5$. -/
@[category test, AMS 11]
theorem twenty_nine_prime : Nat.Prime (2 ^ 2 + 5 ^ 2) := by
  norm_num

/--
Zhang Ming-Zhi's question: is every odd integer $m > 1$ of the form $a + b$ with
$0 < a < b$ and $a^2 + b^2$ prime?
-/
@[category research open, AMS 11]
theorem conjecture : ∀ m : ℕ, Odd m → 1 < m →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = m ∧ Nat.Prime (a ^ 2 + b ^ 2) := by
  sorry

end OeisA36468
