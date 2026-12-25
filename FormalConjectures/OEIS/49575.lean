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
- [A000041](https://oeis.org/A000041)
-/

@[expose] public section

namespace OeisA49575

open Nat

/-- $p(2) = 2$ is prime. -/
@[category test, AMS 11]
theorem partitionNumber_two_prime : (partitionNumber 2).Prime := by
  decide +native

/-- $p(4) = 5$ is prime. -/
@[category test, AMS 11]
theorem partitionNumber_four_prime : (partitionNumber 4).Prime := by
  decide +native

/-- $p(6) = 11$ is prime. -/
@[category test, AMS 11]
theorem partitionNumber_six_prime : (partitionNumber 6).Prime := by
  decide +native

/-- $p(7) = 15$ is not prime. -/
@[category test, AMS 11]
theorem partitionNumber_seven_not_prime : ¬ (partitionNumber 7).Prime := by
  decide +native

/--
Conjecture: infinitely many values of the partition function $p(n)$ are prime.
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {n : ℕ | (partitionNumber n).Prime} := by
  sorry

end OeisA49575
