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
# Mathoverflow 301747: Integers of the form $x^4-y^3+z^2$

Zhi-Wei Sun conjectured that every integer $m$, including negative integers and zero, can be
written as $m=x^4-y^3+z^2$ with positive integers $x,y,z$. He verified this for all
$|m|\le 10^5$.

*References:*
- [mathoverflow/301747](https://mathoverflow.net/questions/301747).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A266152](https://oeis.org/A266152).
- Z.-W. Sun, *New conjectures on representations of integers (I)*,
  [Nanjing Univ. J. Math. Biquarterly 34 (2017)](http://maths.nju.edu.cn/~zwsun/179b.pdf).
-/

@[expose] public section

namespace Mathoverflow301747

/-- Sun's conjecture: every integer $m$ can be written as $x^4-y^3+z^2$ with positive integers
$x,y,z$. -/
@[category research open, AMS 11]
theorem mathoverflow_301747 :
    ∀ m : ℤ, ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m = x ^ 4 - y ^ 3 + z ^ 2 := by
  sorry

/-- The example $-1=1^4-3^3+5^2$ from the source. -/
@[category test, AMS 11]
theorem mathoverflow_301747.test_neg_one :
    (-1 : ℤ) = 1 ^ 4 - 3 ^ 3 + 5 ^ 2 := by
  norm_num

end Mathoverflow301747
