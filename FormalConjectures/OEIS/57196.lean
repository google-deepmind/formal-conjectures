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
# Primes of the form $2^k + 9$

OEIS A057196 lists the exponents $k$ such that $2^k + 9$ is prime, beginning with
$1, 2, 3, 5, 6, 7, 9, 10, 18, \dots$. It is not known whether there are infinitely many
primes of the form $2^k + 9$.

*References:*
- [A057196](https://oeis.org/A057196)
- [Conrad] Keith Conrad, [Patterns in Primes](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/prime-patterns-1.pdf#page=9), §4, p. 9.
-/

@[expose] public section

namespace OeisA57196

/-- $2^1 + 9 = 11$ is prime. -/
@[category test, AMS 11]
theorem eleven_mem : Nat.Prime (2 ^ 1 + 9) := by
  norm_num

/-- $2^2 + 9 = 13$ is prime. -/
@[category test, AMS 11]
theorem thirteen_mem : Nat.Prime (2 ^ 2 + 9) := by
  norm_num

/-- $2^3 + 9 = 17$ is prime. -/
@[category test, AMS 11]
theorem seventeen_mem : Nat.Prime (2 ^ 3 + 9) := by
  norm_num

/-- $2^5 + 9 = 41$ is prime. -/
@[category test, AMS 11]
theorem forty_one_mem : Nat.Prime (2 ^ 5 + 9) := by
  norm_num

/-- $2^4 + 9 = 25$ is not prime. -/
@[category test, AMS 11]
theorem twenty_five_not_prime : ¬ Nat.Prime (2 ^ 4 + 9) := by
  norm_num

/--
Conjecture: there are infinitely many primes of the form $2^k + 9$.
This expectation is stated in [Conrad, *Patterns in Primes*, §4, p. 9](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/prime-patterns-1.pdf#page=9).
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {p : ℕ | p.Prime ∧ ∃ k : ℕ, p = 2 ^ k + 9} := by
  sorry

end OeisA57196
