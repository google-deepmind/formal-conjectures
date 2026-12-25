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
# Tao's Optimization Constant 4c / Behrend constant for three-term progression-free sets

*References:*
- [Tao's Optimization Constant 4c](https://teorth.github.io/optimizationproblems/constants/4c.html)
- [Beh1946] Behrend, F. A., *On sets of integers which contain no three terms in
  arithmetical progression*, Proc. Nat. Acad. Sci. U.S.A. 32 (1946), 331--332.
- [EHPS2024] Elsholtz, C., Hunter, Z., Proske, L. and Sauermann, L., *Improving Behrend's
  construction: Sets without arithmetic progressions in integers and over finite fields*,
  [arXiv:2406.12290](https://arxiv.org/abs/2406.12290) (2024).
-/

@[expose] public section

open Filter

namespace Constant4c

/-- The base-2 logarithm. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- **Tao's Optimization Constant 4c / Behrend constant for three-term progression-free
sets**:
$$C_{4c} = \limsup_{N \to \infty}
  \frac{\log_2(N / r_3(N))}{\sqrt{\log_2 N}},$$
where `r_3(N)` is the largest size of a subset of `{1, …, N}` containing no non-trivial
three-term arithmetic progression. -/
@[optimization_constant "4c"]
noncomputable def C4c : ℝ :=
  limsup (fun N : ℕ =>
    log2 ((N : ℝ) / (Set.IsAPOfLengthFree.maxCard 3 N : ℝ)) /
      Real.sqrt (log2 (N : ℝ))) atTop

/-- The trivial lower bound: `r_3(N) ≤ N`, so the ratio is nonnegative. -/
@[category research solved, AMS 5]
theorem c4c_lower_bound : (0 : ℝ) ≤ C4c := by
  sorry

/-- The upper bound `2√(log₂(24/7)) ≈ 2.665539` of Elsholtz, Hunter, Proske and Sauermann
[EHPS2024]; Behrend's original construction gives the weaker `2√2`. -/
@[category research solved, AMS 5]
theorem c4c_upper_bound : C4c ≤ 2 * Real.sqrt (log2 (24 / 7)) := by
  sorry

def c4c_eq.answer : ℝ := sorry

/-- What is the exact value of `C4c`? No positive lower bound is known; the best upper bound
is `2√(log₂(24/7))`. -/
@[category research open, question value, AMS 5]
theorem c4c_eq : C4c = c4c_eq.answer := by
  sorry

end Constant4c
