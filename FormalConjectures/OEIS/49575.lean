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

meta import FormalConjecturesForMathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Prime partition numbers

OEIS A049575 lists the prime values of the partition function $p(n)$, beginning with
$2, 3, 5, 7, 11, 101, 17977, \dots$. Here $p(n)$ is the number of ways of writing $n$ as a sum of
positive integers, disregarding order. Heuristics based on the Hardy--Ramanujan asymptotic suggest
that infinitely many values of $p(n)$ are prime, but this is not known.

*References:*
- [A049575](https://oeis.org/A049575)
- [A257662](https://oeis.org/A257662)
- [A000041](https://oeis.org/A000041)
-/

@[expose] public section

namespace OeisA49575

open Nat

/-- The values $p(0) = 1$ and $p(1) = 1$ are not prime, so they are excluded. -/
@[category test, AMS 11]
theorem partitionNumber_zero_one_excluded :
    ¬ (partitionNumber 0).Prime ∧ ¬ (partitionNumber 1).Prime := by
  rw [partitionNumber_zero, partitionNumber_one]
  norm_num

/-- $p(2) = 2$. -/
@[category test, AMS 11]
theorem partitionNumber_two_eq : partitionNumber 2 = 2 := by
  decide +native

/-- $p(3) = 3$. -/
@[category test, AMS 11]
theorem partitionNumber_three_eq : partitionNumber 3 = 3 := by
  decide +native

/-- $p(4) = 5$. -/
@[category test, AMS 11]
theorem partitionNumber_four_eq : partitionNumber 4 = 5 := by
  decide +native

/-- $p(5) = 7$. -/
@[category test, AMS 11]
theorem partitionNumber_five_eq : partitionNumber 5 = 7 := by
  decide +native

/-- $p(6) = 11$. -/
@[category test, AMS 11]
theorem partitionNumber_six_eq : partitionNumber 6 = 11 := by
  decide +native

/-- $p(7) = 15$ is not prime. -/
@[category test, AMS 11]
theorem partitionNumber_seven_not_prime : ¬ (partitionNumber 7).Prime := by
  decide +native

/--
Conjecture: infinitely many values of the partition function $p(n)$ are prime.
See [OEIS A257662](https://oeis.org/A257662), which records this infinitude conjecture.
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {n : ℕ | (partitionNumber n).Prime} := by
  sorry

end OeisA49575
