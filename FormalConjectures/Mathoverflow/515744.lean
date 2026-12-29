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
# Mathoverflow 515744

Is every prime $p \geq 3$ expressible as $2p_1 - p_2$ for distinct primes $p_1, p_2$?
This is a difference analogue of Lemoine's conjecture, which states that every odd integer
greater than 5 is the sum of a prime and twice a prime. Here, the conjecture implies that
$p, p_1, p_2$ form a non-constant three-term arithmetic progression of primes.

*References:*
- [mathoverflow/515744](https://mathoverflow.net/questions/515744), asked by user
  [*MaximkaRpeka123*](https://mathoverflow.net/users/561042/maximkarpeka123).
-/

@[expose] public section

namespace Mathoverflow515744

/-- Every prime $p \geq 3$ can be expressed as $p = 2p_1 - p_2$ for distinct primes $p_1, p_2$. -/
@[category research open, question, AMS 11]
theorem mathoverflow_515744 :
    ∀ p : ℕ, Nat.Prime p → 3 ≤ p →
      ∃ p1 p2 : ℕ, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 ≠ p2 ∧ p + p2 = 2 * p1 := by
  sorry

@[category test, AMS 11]
theorem test_p_3 :
    ∃ p1 p2 : ℕ, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 ≠ p2 ∧ 3 + p2 = 2 * p1 := by
  use 5, 7
  constructor; exact Nat.prime_five
  constructor; exact Nat.prime_seven
  constructor; decide
  norm_num

@[category test, AMS 11]
theorem test_p_13 :
    ∃ p1 p2 : ℕ, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 ≠ p2 ∧ 13 + p2 = 2 * p1 := by
  use 37, 61
  constructor; exact by norm_num
  constructor; exact by norm_num
  constructor; decide
  norm_num

end Mathoverflow515744
