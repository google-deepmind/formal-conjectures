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
# OEIS A393176

The sequence of smallest positive integers $k$ such that the digit reversal of $k$, when written in
all bases $2$ to $n$, shares a non-trivial factor with $k$.
Such a $k$ exists for every $n \ge 2$, as proved by wanghuan-520.

*References:*
- [OEIS A393176](https://oeis.org/A393176).
- [wanghuan-520, Lean proof for OEIS A393176](https://github.com/wanghuan-520/formal-conjectures/blob/bdd72d903741276220448847e7ac2caa8fc82852/research/oeis-a393176/DigitReversal.lean).
-/

@[expose] public section

namespace OeisA393176

/-- The digit reversal of $k$ when written in base $b$. -/
def revBase (b k : ℕ) : ℕ :=
  Nat.ofDigits b (Nat.digits b k).reverse

/-- For every $n \ge 2$, there exists a positive integer $k$ such that for all bases $2 \le b \le n$,
$k$ and its base-$b$ digit reversal share a factor strictly greater than 1.

Proved by [wanghuan-520](https://github.com/wanghuan-520), who showed that
$k = \operatorname{lcm}(3, 4, \ldots, n + 1)$ works: for every base $2 \le b \le n$,
$b + 1$ divides both $k$ and its base-$b$ reversal.
See [wanghuan-520's Lean proof](https://github.com/wanghuan-520/formal-conjectures/blob/bdd72d903741276220448847e7ac2caa8fc82852/research/oeis-a393176/DigitReversal.lean#L74-L77). -/
@[category research solved, AMS 11]
theorem exists_reversal_shares_factor :
    ∀ n : ℕ, 2 ≤ n →
      ∃ k : ℕ, 0 < k ∧ ∀ b : ℕ, 2 ≤ b → b ≤ n → 1 < Nat.gcd k (revBase b k) := by
  sorry

end OeisA393176
