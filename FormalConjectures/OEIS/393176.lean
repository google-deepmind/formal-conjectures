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
all bases $2$ to $n$, shares a non-trivial factor with $k$. It is unknown whether such a $k$ exists
for every $n \ge 2$.

*References:*
- [OEIS A393176](https://oeis.org/A393176).
-/

@[expose] public section

namespace OeisA393176

/-- The digit reversal of $k$ when written in base $b$. -/
def revBase (b k : ℕ) : ℕ :=
  Nat.ofDigits b (Nat.digits b k).reverse

/-- For every $n \ge 2$, there exists a positive integer $k$ such that for all bases $2 \le b \le n$,
$k$ and its base-$b$ digit reversal share a factor strictly greater than 1. -/
@[category research open, AMS 11]
theorem exists_reversal_shares_factor :
    ∀ n : ℕ, 2 ≤ n →
      ∃ k : ℕ, 0 < k ∧ ∀ b : ℕ, 2 ≤ b → b ≤ n → 1 < Nat.gcd k (revBase b k) := by
  sorry

end OeisA393176
