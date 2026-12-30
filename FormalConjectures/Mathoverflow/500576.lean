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
# Mathoverflow 500576

The problem asks for the existence of an infinite sequence of positive odd integers 
$\{j_k\}_{k \in \mathbb{N}}$ such that:
1. The sequence is strictly increasing.
2. The fractional parts $\{j_k\sqrt{2}\}$ lie in $[1/4, 3/4]$.
3. For indices $k, l < m$, and factorizations $j_m^2 - j_l^2 = ab$ and $j_m^2 - j_k^2 = cd$
   where $a, c > 2 j_m$, the relation $a = b + c + d$ never holds.

*References:*
- [mathoverflow/500576](https://mathoverflow.net/questions/500576), asked by user
  [*user535560*](https://mathoverflow.net/users/535560).
-/

@[expose] public section

namespace Mathoverflow500576

open Real

/-- The conjecture states that there exists an infinite strictly increasing sequence of 
positive odd integers satisfying the specific fractional part and divisor conditions. -/
@[category research open, AMS 11 37]
theorem mathoverflow_500576_exists_sequence :
    ∃ j : ℕ → ℕ, StrictMono j ∧ (∀ k, Odd (j k) ∧ 0 < j k) ∧
      (∀ k, (1 / 4 : ℝ) ≤ Int.fract (j k * sqrt 2) ∧ Int.fract (j k * sqrt 2) ≤ 3 / 4) ∧
      (∀ k l m : ℕ, k < m → l < m →
        ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
        (j m)^2 = (j l)^2 + a * b → (j m)^2 = (j k)^2 + c * d → 
        a > 2 * j m → c > 2 * j m → a ≠ b + c + d) := by
  sorry

end Mathoverflow500576
