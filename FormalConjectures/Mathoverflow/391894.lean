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
# Mathoverflow 391894: Values $2m^2-1$ and $2m^2-16$ as sums of two fourth powers

The identities $2(n^2+n+1)^2-1=n^4+(n+1)^4$ and
$2(n^2+3)^2-2^4=(n+1)^4+(n-1)^4$ give families of solutions. Zhi-Wei Sun asked whether there
are infinitely many positive integers $m$ for which these expressions are sums of two fourth
powers whose bases differ by more than in these families.

*References:*
- [mathoverflow/391894](https://mathoverflow.net/questions/391894).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A343913](https://oeis.org/A343913).
- [OEIS A343917](https://oeis.org/A343917).
-/

@[expose] public section

namespace Mathoverflow391894

/-- Are there infinitely many positive integers $m$ such that $2m^2-1=x^4+y^4$ for some
nonnegative integers $x,y$ with $|x-y|>1$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_391894 :
    Set.Infinite {m : ℕ | 0 < m ∧ ∃ x y : ℕ,
      1 < |(x : ℤ) - (y : ℤ)| ∧
      2 * (m : ℤ) ^ 2 - 1 = (x : ℤ) ^ 4 + (y : ℤ) ^ 4} := by
  sorry

/-- Are there infinitely many positive integers $m$ such that $2m^2-2^4=x^4+y^4$ for some
nonnegative integers $x,y$ with $|x-y|>2$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_391894.variants.sixteen :
    Set.Infinite {m : ℕ | 0 < m ∧ ∃ x y : ℕ,
      2 < |(x : ℤ) - (y : ℤ)| ∧
      2 * (m : ℤ) ^ 2 - 2 ^ 4 = (x : ℤ) ^ 4 + (y : ℤ) ^ 4} := by
  sorry

/-- The example $2\cdot 188717259^2-1=15335^4+11234^4$. -/
@[category test, AMS 11]
theorem mathoverflow_391894.test_example :
    2 * (188717259 : ℤ) ^ 2 - 1 = 15335 ^ 4 + 11234 ^ 4 := by
  norm_num

end Mathoverflow391894
