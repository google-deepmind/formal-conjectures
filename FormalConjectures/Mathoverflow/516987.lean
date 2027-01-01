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
# A product over gaps between consecutive prime powers

*References:*
- [John McVey, MathOverflow 516987](https://mathoverflow.net/questions/516987)
-/

@[expose] public section

namespace Mathoverflow516987

/--
McVey's conjecture: let $q$ run through prime powers (including primes) and
let $d$ be the least positive integer such that $q+d$ is a prime power, possibly
of a different prime. Then $\prod_{i=1}^d(q+i)/(q-i)$ tends to $1$ as $q$ tends
to infinity. We take $q\ge 3$ to omit the initial range. Bertrand's postulate
ensures $d<q$.
-/
@[category research open, AMS 11]
theorem prime_power_gap_product :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 3 ≤ N ∧
      ∀ q : ℕ, N ≤ q → IsPrimePow q → ∀ d : ℕ,
        IsLeast {k : ℕ | 0 < k ∧ IsPrimePow (q + k)} d →
        |(∏ i ∈ Finset.Icc 1 d, ((q : ℝ) + i) / (q - (i : ℝ))) - 1| < ε := by
  sorry

end Mathoverflow516987
