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
# Sun's Conjecture on Weighted Sums of Four Primes

Let $p_i$ denote the $i$-th prime, so that the weight of a prime $p$ is its index $\pi(p)$.
Zhi-Wei Sun (October 8, 2025) conjectured that every integer $n \ge 3070$ can be written as a
weighted sum of four primes, $n = i\, p_i + j\, p_j + k\, p_k + l\, p_l$ with $i, j, k, l \ge 1$.
The conjecture has been verified for all $n \le 5 \cdot 10^8$ (November 2026).

*References:*
- [OEIS A033286](https://oeis.org/A033286)
-/

@[expose] public section

namespace SunWeightedFourPrimes

/-- The $i$-th term of OEIS A033286: $i \cdot p_i$, where $p_i$ is the $i$-th prime ($i \ge 1$). -/
noncomputable def weightedPrime (i : ℕ) : ℕ :=
  i * Nat.nth Nat.Prime (i - 1)

/--
**Sun's conjecture** ([OEIS A033286](https://oeis.org/A033286), Zhi-Wei Sun, Oct 8 2025):
every integer $n \ge 3070$ is a sum of four terms of the form $i \cdot p_i$.
-/
@[category research open, AMS 11]
theorem sun_weighted_four_primes (n : ℕ) (hn : 3070 ≤ n) :
    ∃ i j k l : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < l ∧
      n = weightedPrime i + weightedPrime j + weightedPrime k + weightedPrime l := by
  sorry

/-- $1 \cdot p_1 = 2$. -/
@[category test, AMS 11]
theorem weightedPrime_one : weightedPrime 1 = 2 := by
  simp [weightedPrime]

/-- $2 \cdot p_2 = 6$. -/
@[category test, AMS 11]
theorem weightedPrime_two : weightedPrime 2 = 6 := by
  simp [weightedPrime]

/-- $4 \cdot p_4 = 28$. -/
@[category test, AMS 11]
theorem weightedPrime_four : weightedPrime 4 = 28 := by
  simp [weightedPrime]

/-- $8 = 2 + 2 + 2 + 2$ is a sum of four terms $1 \cdot p_1$. -/
@[category test, AMS 11]
theorem eight_eq_four_weightedPrimes_one :
    8 = weightedPrime 1 + weightedPrime 1 + weightedPrime 1 + weightedPrime 1 := by
  simp [weightedPrime]

/-- $38 = 28 + 6 + 2 + 2$. -/
@[category test, AMS 11]
theorem thirtyeight_sum :
    38 = weightedPrime 4 + weightedPrime 2 + weightedPrime 1 + weightedPrime 1 := by
  simp [weightedPrime]

end SunWeightedFourPrimes
