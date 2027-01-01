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
# Mathoverflow 480766

Are there infinitely many triples of integers $(x,y,z)$ satisfying
$x^4+y^3+z^2+1=0$? Since $\frac14+\frac13+\frac12>1$, heuristics suggest that there are
infinitely many solutions.

*References:*
- [mathoverflow/480766](https://mathoverflow.net/questions/480766), asked by user
  [*Bogdan Grechuk*](https://mathoverflow.net/users/89064/bogdan-grechuk).
- B. Grechuk, *A systematic approach to Diophantine equations: open problems*,
  [arXiv:2404.08518](https://arxiv.org/abs/2404.08518).
-/

@[expose] public section

namespace Mathoverflow480766

/-- Are there infinitely many integer solutions $(x,y,z)$ of $x^4+y^3+z^2+1=0$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_480766 :
    {t : ℤ × ℤ × ℤ | t.1 ^ 4 + t.2.1 ^ 3 + t.2.2 ^ 2 + 1 = 0}.Infinite := by
  sorry

/-- The triple $(1,-3,5)$ is a solution. -/
@[category test, AMS 11]
theorem mathoverflow_480766.test_solution :
    (1 : ℤ) ^ 4 + (-3 : ℤ) ^ 3 + (5 : ℤ) ^ 2 + 1 = 0 := by
  norm_num

end Mathoverflow480766
