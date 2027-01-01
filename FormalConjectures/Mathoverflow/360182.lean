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
# Mathoverflow 360182: Infinitely many primes of the form $x^2+(x+y)y^2$

Zhi-Wei Sun asked whether there are infinitely many primes of the form
$x^2+(x+y)y^2=x^2+xy^2+y^3$ with positive integers $x$ and $y$. This would follow from his
conjecture that every integer $n>1$ can be written as $x+y$ with positive integers $x,y$
such that both $x+ny$ and $x^2+ny^2$ are prime.

*References:*
- [mathoverflow/360182](https://mathoverflow.net/questions/360182).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A232174](https://oeis.org/A232174).
-/

@[expose] public section

namespace Mathoverflow360182

/-- Are there infinitely many primes of the form $x^2+(x+y)y^2$ with positive integers
$x$ and $y$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_360182 :
    {p : ℕ | p.Prime ∧ ∃ x y : ℕ,
      0 < x ∧ 0 < y ∧ p = x ^ 2 + (x + y) * y ^ 2}.Infinite := by
  sorry

/-- The prime $3=1^2+(1+1)\cdot 1^2$ has the required form. -/
@[category test, AMS 11]
theorem mathoverflow_360182.test_three :
    Nat.Prime 3 ∧ (3 : ℕ) = 1 ^ 2 + (1 + 1) * 1 ^ 2 := by
  norm_num

end Mathoverflow360182
