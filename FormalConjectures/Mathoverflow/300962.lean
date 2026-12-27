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
# Mathoverflow 300962: Integers as two triangular numbers and two powers of $5$

Let $T_a=a(a+1)/2$ for $a\in\mathbb{N}=\{0,1,2,\ldots\}$. Zhi-Wei Sun conjectured that every
integer $n>1$ is the sum of two triangular numbers and two powers of $5$. The OEIS records
that this has been verified for all $n$ from $2$ to $10^{10}$.

*References:*
- [mathoverflow/300962](https://mathoverflow.net/questions/300962).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A303389](https://oeis.org/A303389).
-/

@[expose] public section

namespace Mathoverflow300962

/-- Sun's conjecture: every integer $n>1$ is equal to $T_a+T_b+5^c+5^d$ for some nonnegative
integers $a,b,c,d$. -/
@[category research open, AMS 11]
theorem mathoverflow_300962 :
    ∀ n : ℕ, 1 < n → ∃ a b c d : ℕ,
      n = a * (a + 1) / 2 + b * (b + 1) / 2 + 5 ^ c + 5 ^ d := by
  sorry

/-- The example $7=T_0+T_1+5^0+5^1$ from the source. -/
@[category test, AMS 11]
theorem mathoverflow_300962.test_seven :
    (7 : ℕ) = 0 * (0 + 1) / 2 + 1 * (1 + 1) / 2 + 5 ^ 0 + 5 ^ 1 := by
  norm_num

end Mathoverflow300962
