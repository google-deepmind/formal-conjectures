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
# Mathoverflow 484996

Is there an irrational number such that, in every integer base $b\ge 2$, only two distinct
digits occur infinitely often in its expansion? The digits that occur may depend on the base.

For an irrational number, at least two distinct digits occur infinitely often in every base,
since an eventually constant expansion represents a rational number. Thus "only two" can be read
as exactly two.

*References:*
- [mathoverflow/484996](https://mathoverflow.net/questions/484996), asked by user
  [*Elliot Glazer*](https://mathoverflow.net/users/109573/elliot-glazer).
-/

@[expose] public section

namespace Mathoverflow484996

/-- The set of digits that occur infinitely often after the radix point in the base-$b$
expansion of the fractional part of $x$. -/
def recurrentDigits (b : ℕ) (x : ℝ) : Set ℕ :=
  {d : ℕ | {n : ℕ | NormalNumber.digitSeq b x n = d}.Infinite}

/-- Is there an irrational number such that in every integer base $b\ge 2$ exactly two distinct
digits occur infinitely often? -/
@[category research open, question, AMS 11]
theorem mathoverflow_484996 :
    ∃ x : ℝ, Irrational x ∧ ∀ b : ℕ, 2 ≤ b → (recurrentDigits b x).ncard = 2 := by
  sorry

/-- Is there a non-Liouville irrational number such that in base $3$ and in base $4$ exactly two
distinct digits occur infinitely often? -/
@[category research open, question, AMS 11]
theorem mathoverflow_484996.variants.non_liouville :
    ∃ x : ℝ, Irrational x ∧ ¬ Liouville x ∧
      (recurrentDigits 3 x).ncard = 2 ∧ (recurrentDigits 4 x).ncard = 2 := by
  sorry

end Mathoverflow484996
