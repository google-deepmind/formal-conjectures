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
# MathOverflow 521027: a constrained Euler brick

An Euler brick is a triple of distinct positive integers $a, b, c$ such that $a^2 + b^2$,
$a^2 + c^2$ and $b^2 + c^2$ are all perfect squares. The question asks whether there is an Euler
brick for which, in addition, $ab + bc + ca + 1$ is a perfect square and $a + b + c$ is a perfect
cube. A computer search reported in the question found no solution with $a, b, c \le 10000$.

*References:*
- [MathOverflow 521027](https://mathoverflow.net/questions/521027)
  **Does an Euler brick with $ab+bc+ca+1$ a perfect square and $a+b+c$ a perfect cube exist,
  where $a, b, c$ are distinct positive integers?**
- [Euler brick](https://en.wikipedia.org/wiki/Euler_brick)
- See also `FormalConjectures/Wikipedia/EulerBrick.lean`.
-/

@[expose] public section

namespace Mathoverflow521027

/--
Does there exist an Euler brick $(a, b, c)$ of distinct positive integers such that
$ab + bc + ca + 1$ is a perfect square and $a + b + c$ is a perfect cube?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_521027 :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      IsSquare (a ^ 2 + b ^ 2) ∧ IsSquare (a ^ 2 + c ^ 2) ∧ IsSquare (b ^ 2 + c ^ 2) ∧
      IsSquare (a * b + b * c + c * a + 1) ∧ ∃ k : ℕ, a + b + c = k ^ 3 := by
  sorry

/-- $(44, 117, 240)$ is an Euler brick. -/
@[category test, AMS 11]
theorem isEulerBrick_44_117_240 :
    IsSquare (44 ^ 2 + 117 ^ 2) ∧ IsSquare (44 ^ 2 + 240 ^ 2) ∧
      IsSquare (117 ^ 2 + 240 ^ 2) := by
  exact ⟨⟨125, by norm_num⟩, ⟨244, by norm_num⟩, ⟨267, by norm_num⟩⟩

end Mathoverflow521027
