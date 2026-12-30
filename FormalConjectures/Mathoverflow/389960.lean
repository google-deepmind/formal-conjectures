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
# Mathoverflow 389960: Natural numbers as floors of weighted sums of four cubes

Zhi-Wei Sun conjectured that every natural number $n$, including $0$, can be written as
$$n=\left\lfloor\frac{a^3+b^3}{2}+\frac{c^3+d^3}{6}\right\rfloor$$
with natural numbers $a,b,c,d$ satisfying $a\ge\max\{b,1\}$ and $c\ge\max\{d,1\}$.
The OEIS records verification for all $n$ up to $10^5$.

*References:*
- [mathoverflow/389960](https://mathoverflow.net/questions/389960).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A343326](https://oeis.org/A343326).
-/

@[expose] public section

namespace Mathoverflow389960

/-- Every natural number is the floor of $(a^3+b^3)/2+(c^3+d^3)/6$ for natural numbers
$a,b,c,d$ with $a\ge\max\{b,1\}$ and $c\ge\max\{d,1\}$. -/
@[category research open, AMS 11]
theorem mathoverflow_389960 :
    ∀ n : ℕ, ∃ a b c d : ℕ,
      max b 1 ≤ a ∧ max d 1 ≤ c ∧
      (n : ℤ) = ⌊((a : ℚ) ^ 3 + (b : ℚ) ^ 3) / 2 +
        ((c : ℚ) ^ 3 + (d : ℚ) ^ 3) / 6⌋ := by
  sorry

/-- Is there any pair of positive integers $m,n$ such that every natural number is the floor
of $(a^3+b^3)/m+(c^3+d^3)/n$ for some natural numbers $a,b,c,d$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_389960.variants.general :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      ∀ N : ℕ, ∃ a b c d : ℕ,
        (N : ℤ) = ⌊((a : ℚ) ^ 3 + (b : ℚ) ^ 3) / (m : ℚ) +
          ((c : ℚ) ^ 3 + (d : ℚ) ^ 3) / (n : ℚ)⌋ := by
  sorry

end Mathoverflow389960
