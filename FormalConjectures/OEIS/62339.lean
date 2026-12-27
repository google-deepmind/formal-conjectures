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
# Primes whose decimal digits sum to $4$

OEIS A062339 lists the primes whose base-$10$ digits sum to $4$, beginning with
$13, 31, 103, 211, 1021, 1201, 2011, 3001, \dots$. The OEIS entry asks whether this sequence
is infinite.

*References:*
- [A062339](https://oeis.org/A062339)
-/

@[expose] public section

namespace OeisA62339

/-- $13$ is prime and $1 + 3 = 4$. -/
@[category test, AMS 11]
theorem thirteen_mem : Nat.Prime 13 ∧ (Nat.digits 10 13).sum = 4 := by
  refine ⟨by norm_num, ?_⟩
  decide

/-- $31$ is prime and $3 + 1 = 4$. -/
@[category test, AMS 11]
theorem thirty_one_mem : Nat.Prime 31 ∧ (Nat.digits 10 31).sum = 4 := by
  refine ⟨by norm_num, ?_⟩
  decide

/-- $103$ is prime and $1 + 0 + 3 = 4$. -/
@[category test, AMS 11]
theorem one_hundred_three_mem : Nat.Prime 103 ∧ (Nat.digits 10 103).sum = 4 := by
  refine ⟨by norm_num, ?_⟩
  decide

/-- $1021$ is prime and $1 + 0 + 2 + 1 = 4$. -/
@[category test, AMS 11]
theorem one_thousand_twenty_one_mem : Nat.Prime 1021 ∧ (Nat.digits 10 1021).sum = 4 := by
  refine ⟨by norm_num, ?_⟩
  decide

/-- $2$ is prime but its digit sum is $2 \ne 4$. -/
@[category test, AMS 11]
theorem two_digit_sum : (Nat.digits 10 2).sum ≠ 4 := by
  decide

/-- $22$ has digit sum $4$ but is not prime. -/
@[category test, AMS 11]
theorem twenty_two_not_prime : (Nat.digits 10 22).sum = 4 ∧ ¬ Nat.Prime 22 := by
  refine ⟨?_, by norm_num⟩
  decide

/--
Question: are there infinitely many primes whose decimal digits sum to $4$?
-/
@[category research open, question, AMS 11]
theorem conjecture : Set.Infinite {p : ℕ | p.Prime ∧ (Nat.digits 10 p).sum = 4} := by
  sorry

end OeisA62339
