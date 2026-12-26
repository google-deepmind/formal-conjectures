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
# Mathoverflow 302465: Representing positive integers as a refinement of four squares

Zhi-Wei Sun asked whether every positive integer $n$ can be written as
$n=w^2+x^2(1+2y^2+2z^2)$ with integers $w,x,y,z$ and $x\ne 0$.
Since $2y^2+2z^2=(y+z)^2+(y-z)^2$, a positive answer implies Lagrange's four-square theorem.

*References:*
- [mathoverflow/302465](https://mathoverflow.net/questions/302465).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A275738](https://oeis.org/A275738).
- [Z.-W. Sun, Refining Lagrange's four-square theorem](https://arxiv.org/abs/1604.06723).
-/

@[expose] public section

namespace Mathoverflow302465

/-- Can every positive integer $n$ be written as $w^2+x^2(1+2y^2+2z^2)$ with
$w,x,y,z\in\mathbb Z$ and $x\ne 0$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_302465 :
    ∀ n : ℕ, 0 < n → ∃ w x y z : ℤ,
      x ≠ 0 ∧ (n : ℤ) = w ^ 2 + x ^ 2 * (1 + 2 * y ^ 2 + 2 * z ^ 2) := by
  sorry

end Mathoverflow302465
