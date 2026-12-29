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
# Mathoverflow 513030

Call a sequence of $2k$ consecutive primes $p_1 < p_2 < \dots < p_{2k}$ symmetric if
$p_i + p_{2k+1-i}$ is the same constant $S$ for every $i$, equivalently if the sequence of
consecutive prime gaps is a palindrome. Are there symmetric runs of consecutive primes of
arbitrary length? This would follow from the Hardy–Littlewood prime tuples conjecture.

*References:*
- [mathoverflow/513030](https://mathoverflow.net/questions/513030)
- [OEIS A081235](https://oeis.org/A081235)
-/

@[expose] public section

namespace Mathoverflow513030

/-- For every $k \geq 1$ there is a symmetric run of $2k$ consecutive primes: an index $m$ and a
constant $S$ such that the primes with indices $m + i$ and $m + (2k - 1 - i)$ add up to $S$,
where primes are indexed starting from $0$. -/
@[category research open, question, AMS 11]
theorem mathoverflow_513030 :
    ∀ k : ℕ, 1 ≤ k → ∃ m S : ℕ, ∀ i : ℕ, i < 2 * k →
      Nat.nth Nat.Prime (m + i) + Nat.nth Nat.Prime (m + (2 * k - 1 - i)) = S := by
  sorry

end Mathoverflow513030
