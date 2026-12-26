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
# Mathoverflow 415268: Nonnegative rationals as a fourth power plus a cube plus a square

Zhi-Wei Sun's $4$-$3$-$2$ conjecture states that every nonnegative rational number $r$ can be
written as $r=x^4+y^3+z^2$ with nonnegative rational numbers $x,y,z$.
It suffices to consider nonnegative integers $r$, since $m/n=(mn^{11})/n^{12}$.
The conjecture was verified for integers up to $2\cdot 10^5$. By a result of Roth, almost all
positive integers are sums of a fourth power, a cube and a square of positive integers.

*References:*
- [mathoverflow/415268](https://mathoverflow.net/questions/415268).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A350714](https://oeis.org/A350714).
-/

@[expose] public section

namespace Mathoverflow415268

/-- Can every nonnegative rational number be written as $x^4+y^3+z^2$ with nonnegative
rational numbers $x,y,z$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_415268 :
    ∀ r : ℚ, 0 ≤ r →
      ∃ x y z : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ r = x ^ 4 + y ^ 3 + z ^ 2 := by
  sorry

end Mathoverflow415268
