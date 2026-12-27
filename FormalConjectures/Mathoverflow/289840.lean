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
# Mathoverflow 289840: Infinitely many integer solutions to $a^4 + b^4 - c^4 = N$

Is there a nonzero integer $N$ such that the equation $a^4 + b^4 - c^4 = N$ has infinitely many
integer solutions $(a, b, c)$? The question as edited also imposes $a, b \ne \pm c$, but Noam
Elkies noted in a comment that this condition is unnecessary, since for fixed $N$ the solutions with
$a = \pm c$ or $b = \pm c$ are finite in number. The condition is therefore omitted here.

*References:*
- [mathoverflow/289840](https://mathoverflow.net/questions/289840)
-/

@[expose] public section

namespace Mathoverflow289840

/-- Is there a nonzero integer $N$ such that $a^4 + b^4 - c^4 = N$ has infinitely many integer
solutions $(a, b, c)$? -/
@[category research open, question, AMS 11 14]
theorem mathoverflow_289840 :
    ∃ N : ℤ, N ≠ 0 ∧ {t : ℤ × ℤ × ℤ | t.1 ^ 4 + t.2.1 ^ 4 - t.2.2 ^ 4 = N}.Infinite := by
  sorry

end Mathoverflow289840
