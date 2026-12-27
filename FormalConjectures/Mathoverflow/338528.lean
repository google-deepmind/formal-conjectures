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
# Mathoverflow 338528: Values of the lexicographically first sequence with no collinear triple

Let $u$ be the lexicographically first sequence of nonnegative integers whose graph has no three
collinear points (OEIS A236266): $0, 0, 1, 1, 4, 3, 8, 2, 2, 5, 7, 4, 5, 8, \dots$ No value occurs
more than twice. This file asks whether every nonnegative integer occurs in $u$, and whether every
nonnegative integer occurs exactly twice.

*References:*
- [mathoverflow/338528](https://mathoverflow.net/questions/338528).
- [OEIS A236266](https://oeis.org/A236266).
-/

@[expose] public section

namespace Mathoverflow338528

/-- The $(n+1)$-st term of OEIS A236266: the least nonnegative integer $v$ such that the point
$(n, v)$ is not collinear with any two earlier points of the graph. -/
noncomputable def collinearFree (n : ℕ) : ℕ :=
  sInf {v : ℕ | ∀ i j : ℕ, i < j → j < n →
    ((j : ℤ) - i) * ((v : ℤ) - collinearFree j) ≠
      ((n : ℤ) - j) * ((collinearFree j : ℤ) - collinearFree i)}
termination_by n
decreasing_by all_goals omega

/-- Does every nonnegative integer occur in the lexicographically first sequence whose graph has no
three collinear points? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_338528 :
    ∀ m : ℕ, ∃ n : ℕ, collinearFree n = m := by
  sorry

/-- Does every nonnegative integer occur exactly twice in the lexicographically first sequence whose
graph has no three collinear points? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_338528.variants.exactly_twice :
    ∀ m : ℕ, {n : ℕ | collinearFree n = m}.ncard = 2 := by
  sorry

end Mathoverflow338528
