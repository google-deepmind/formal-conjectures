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
public import FormalConjectures.ErdosProblems.«757»

/-!
# Tao's Optimization Constant 5b / Sidon set density inside (4,5)-sets

A `(4,5)`-set is a set of reals in which every four-element subset determines at least five
distinct differences. `C5b` is the largest constant `c` such that every finite `(4,5)`-set `A`
contains a Sidon subset of size at least `c |A|`.

The known range is `9/17 ≤ C5b ≤ 4/7`.

*References:*
- [Tao's Optimization Constant 5b](https://teorth.github.io/optimizationproblems/constants/5b.html)
- [GL95] Gyárfás, A., Lehel, J., *Linear sets with five distinct differences among any four
  elements*, J. Combin. Theory Ser. B 64 (1995), 108--118.
- [MT26] Ma, J., Tang, Q., *Largest Sidon subsets in weak Sidon sets*, arXiv:2602.23282
  (2026).
-/

@[expose] public section

namespace Constant5b

/-- **Tao's Optimization Constant 5b**: the supremum of the constants `c` for which every
finite `(4,5)`-set `A` contains a Sidon subset of size at least `c |A|`. This is the same
quantity as the supremum of `Erdos757.IsAdmissible`. -/
@[optimization_constant "5b"]
noncomputable def C5b : ℝ := sSup {c : ℝ | Erdos757.IsAdmissible c}

/-- The lower bound `9/17 ≈ 0.5294` of Ma and Tang [MT26]. -/
@[category research solved, AMS 5]
theorem c5b_lower_bound : 9 / 17 ≤ C5b := by
  sorry

/-- The upper bound `4/7 ≈ 0.5714` of Ma and Tang [MT26]. -/
@[category research solved, AMS 5]
theorem c5b_upper_bound : C5b ≤ 4 / 7 := by
  sorry

def c5b_eq.answer : ℝ := sorry

/-- What is the largest density of a Sidon subset in a `(4,5)`-set? The known range is
`9/17 ≤ C5b ≤ 4/7`; this is Erdős problem 757. -/
@[category research open, question value, AMS 5]
theorem c5b_eq : C5b = c5b_eq.answer := by
  sorry

end Constant5b
