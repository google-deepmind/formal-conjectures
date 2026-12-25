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
# Primes of the form $p^2 + b^4$ with $p$ prime

OEIS A262340 lists the primes of the form $q^2 + b^4$ where $q$ is prime, beginning with
$5, 41, 137, 281, 617, \dots$. It is the intersection of the primes of the form $q^2 + k^2$ with
$q$ prime and the Friedlander--Iwaniec primes of the form $a^2 + b^4$. It is not known whether
there are infinitely many such primes.

*References:*
- [A262340](https://oeis.org/A262340)
- [A028916](https://oeis.org/A028916)
-/

@[expose] public section

namespace OeisA262340

/-- $5 = 2^2 + 1^4$ is prime. -/
@[category test, AMS 11]
theorem five_mem : Nat.Prime (2 ^ 2 + 1 ^ 4) := by
  norm_num

/-- $41 = 5^2 + 2^4$ is prime. -/
@[category test, AMS 11]
theorem forty_one_mem : Nat.Prime (5 ^ 2 + 2 ^ 4) := by
  norm_num

/-- $137 = 11^2 + 2^4$ is prime. -/
@[category test, AMS 11]
theorem one_hundred_thirty_seven_mem : Nat.Prime (11 ^ 2 + 2 ^ 4) := by
  norm_num

/-- $25 = 3^2 + 2^4$ is not prime. -/
@[category test, AMS 11]
theorem twenty_five_not_mem : ¬ Nat.Prime (3 ^ 2 + 2 ^ 4) := by
  norm_num

/--
Conjecture: there are infinitely many primes of the form $q^2 + b^4$ where $q$ is prime.
-/
@[category research open, AMS 11]
theorem conjecture :
    Set.Infinite {n : ℕ | n.Prime ∧ ∃ q b : ℕ, q.Prime ∧ n = q ^ 2 + b ^ 4} := by
  sorry

end OeisA262340
