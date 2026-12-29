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
# Mathoverflow 450483

Do there exist rational numbers $x,y,z$ such that
$$z^3-z=x^4+y^4\ne 0?$$
This is equation (b) of the source. Grechuk lists the corresponding homogeneous equation
$x^4+y^4+z^3t-zt^3=0$ among the open problems on the existence of integer solutions with all
variables nonzero.

*References:*
- [mathoverflow/450483](https://mathoverflow.net/questions/450483), asked by user
  [*Bogdan Grechuk*](https://mathoverflow.net/users/89064/bogdan-grechuk).
- [Gr26] Bogdan Grechuk, *A systematic approach to Diophantine equations: open problems*,
  [arXiv:2404.08518](https://arxiv.org/abs/2404.08518), version 13, December 2026, Table 3.
-/

@[expose] public section

namespace Mathoverflow450483

/-- Do there exist rational numbers $x,y,z$ with $z^3-z=x^4+y^4\ne 0$? -/
@[category research open, question, AMS 11 14]
theorem mathoverflow_450483 :
    ∃ x y z : ℚ, z ^ 3 - z = x ^ 4 + y ^ 4 ∧ x ^ 4 + y ^ 4 ≠ 0 := by
  sorry

/-- The excluded trivial solutions include $z=1$ and $x=y=0$. -/
@[category test, AMS 11]
theorem mathoverflow_450483.test_trivial : (1 : ℚ) ^ 3 - 1 = 0 ^ 4 + 0 ^ 4 := by
  norm_num

end Mathoverflow450483
