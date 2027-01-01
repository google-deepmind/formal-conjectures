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
# Mathoverflow 515053

Does the equation $w^5 + x^5 + y^5 + z^5 = 1$ have a nontrivial integer solution?

Following the source, a solution is nontrivial when $\lvert wxyz\rvert > 1$. This excludes, for
example, the solutions with $w = 1$, $x = -y$ and $z = 0$, and their permutations.

*References:*
- [mathoverflow/515053](https://mathoverflow.net/questions/515053), asked by user
  [*Guruprasad*](https://mathoverflow.net/users/494406/guruprasad).
- [Bra26] J. M. Braun, *The fourth known primitive solution to
  $a^5+b^5+c^5+d^5=e^5$*. [arXiv:2603.05549](https://arxiv.org/abs/2603.05549).
-/

@[expose] public section

namespace Mathoverflow515053

/-- Are there integers $w, x, y, z$ with $w^5 + x^5 + y^5 + z^5 = 1$ and
$\lvert wxyz\rvert > 1$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_515053 :
    ∃ w x y z : ℤ, w ^ 5 + x ^ 5 + y ^ 5 + z ^ 5 = 1 ∧ 1 < |w * x * y * z| := by
  sorry

end Mathoverflow515053
