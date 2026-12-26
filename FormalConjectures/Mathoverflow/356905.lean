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
# Mathoverflow 356905: Squares as $x^2+y^2+2\cdot 4^z$ or $x^2+y^2+5\cdot 4^z$

Zhi-Wei Sun asked whether for every integer $n>1$ there is a nonnegative integer $k$ such
that $n^2-2\cdot 4^k$ or $n^2-5\cdot 4^k$ is a sum of two squares. G. Resta verified this
for all $n$ from $2$ to $6\cdot 10^9$.

The source also asks an analogous question with $x^2+2y^2$ and the terms $2\cdot 4^z$ or
$3\cdot 4^z$. That second question has a negative answer: the OEIS records the
counterexample $n=277099177863$. Only the first question is formalized here.

*References:*
- [mathoverflow/356905](https://mathoverflow.net/questions/356905).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A300510](https://oeis.org/A300510).
- [OEIS A301452](https://oeis.org/A301452).
-/

@[expose] public section

namespace Mathoverflow356905

/-- For every integer $n>1$, are there nonnegative integers $x,y,z$ such that
$n^2=x^2+y^2+2\cdot 4^z$ or $n^2=x^2+y^2+5\cdot 4^z$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_356905 :
    ∀ n : ℕ, 1 < n → ∃ x y z : ℕ,
      n ^ 2 = x ^ 2 + y ^ 2 + 2 * 4 ^ z ∨
      n ^ 2 = x ^ 2 + y ^ 2 + 5 * 4 ^ z := by
  sorry

end Mathoverflow356905
