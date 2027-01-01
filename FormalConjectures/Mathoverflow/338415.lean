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
# Mathoverflow 338415: Ones in the lexicographically first sequence with no arithmetic triple

Let $a$ be the lexicographically first sequence of positive integers such that no three terms
$a(j)$, $a(j + k)$, $a(j + 2k)$ with $k \geq 1$ form an arithmetic progression (OEIS A229037):
$1, 1, 2, 1, 1, 2, 2, 4, 4, 1, \dots$ This file asks whether the term $1$ appears infinitely often
in $a$. The indices at which $a$ takes the value $1$ are OEIS A236246.

*References:*
- [mathoverflow/338415](https://mathoverflow.net/questions/338415).
- [OEIS A229037](https://oeis.org/A229037).
-/

@[expose] public section

namespace Mathoverflow338415

/-- The $(n+1)$-st term of OEIS A229037: the least positive integer $v$ such that the preceding
terms together with $v$ contain no three terms in arithmetic progression at indices in arithmetic
progression. -/
noncomputable def forestFire (n : ℕ) : ℕ :=
  sInf {v : ℕ | 0 < v ∧ ∀ i j : ℕ, i < j → j < n → i + n = 2 * j →
    forestFire i + v ≠ 2 * forestFire j}
termination_by n
decreasing_by all_goals omega

/-- Does the term $1$ appear infinitely often in the lexicographically first sequence of positive
integers with no three terms in arithmetic progression at indices in arithmetic progression? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_338415 : {n : ℕ | forestFire n = 1}.Infinite := by
  sorry

end Mathoverflow338415
