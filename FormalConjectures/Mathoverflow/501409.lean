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
# Mathoverflow 501409: Additive bases from sums of initial primes

Let $S(n)$ be the sum of the first $n$ primes. Zhi-Wei Sun conjectured that every integer
$n\ge5340$ can be written as $S(i)+S(j)+2S(k)$ with positive integers $i,j,k$. This would imply
that the values of $S$ form an asymptotic basis of order four, which is asked separately.

*References:*
- [mathoverflow/501409](https://mathoverflow.net/questions/501409).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A007504](https://oeis.org/A007504).
- [OEIS A387790](https://oeis.org/A387790).
-/

@[expose] public section

namespace Mathoverflow501409

/-- The sum $S(n)$ of the first $n$ primes. -/
noncomputable def S (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, Nat.nth Nat.Prime k

/-- Every integer $n\ge5340$ is $S(i)+S(j)+2S(k)$ for some positive integers $i,j,k$. -/
@[category research open, AMS 11]
theorem mathoverflow_501409 :
    ∀ n : ℕ, 5340 ≤ n →
      ∃ i j k : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ n = S i + S j + 2 * S k := by
  sorry

/-- Is the set $\{S(n):n\ge1\}$ an asymptotic basis of order four? Repetitions are allowed. -/
@[category research open, question, AMS 11]
theorem mathoverflow_501409.variants.asymptotic_basis :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ i j k l : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < l ∧
        n = S i + S j + S k + S l := by
  sorry

end Mathoverflow501409
