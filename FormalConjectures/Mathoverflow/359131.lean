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
# Mathoverflow 359131: Sums of distinct integers whose totients are powers

Zhi-Wei Sun conjectured that, for each positive integer $k$, every sufficiently large integer
$n$ is a sum of $k$ distinct positive integers $n_1,\ldots,n_k$ such that each
$\varphi(n_i)$ is a $k$-th power. For example, $101=1+15+85$, and the totients of these
summands are $1^3$, $2^3$ and $4^3$.

*References:*
- [mathoverflow/359131](https://mathoverflow.net/questions/359131).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A237123](https://oeis.org/A237123).
-/

@[expose] public section

namespace Mathoverflow359131

/-- Sun's conjecture: for every positive integer $k$, every sufficiently large $n$ can be written
as a sum of $k$ distinct positive integers, each of whose totients is a $k$-th power. -/
@[category research open, AMS 11]
theorem mathoverflow_359131 :
    ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ S : Finset ℕ, S.card = k ∧
        (∀ a ∈ S, 0 < a ∧ ∃ x : ℤ, (Nat.totient a : ℤ) = x ^ k) ∧
        ∑ a ∈ S, a = n := by
  sorry

/-- The example $101=1+15+85$ from the source. -/
@[category test, AMS 11]
theorem mathoverflow_359131.test_one_hundred_one :
    (101 : ℕ) = 1 + 15 + 85 ∧ Nat.totient 1 = 1 ^ 3 ∧
      Nat.totient 15 = 2 ^ 3 ∧ Nat.totient 85 = 4 ^ 3 := by
  decide

end Mathoverflow359131
