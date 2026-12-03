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
# Tao's Optimization Constant 3d / Single-set sum-difference exponent

*References:*
- [Tao's Optimization Constant 3d](https://teorth.github.io/optimizationproblems/constants/3d.html)
- [Ru96] Ruzsa, I. Z., *Sums of finite sets*, in *Number Theory: New York Seminar*,
  Springer (1996), 281--293.
- [LiLi26] Lin, H. and Li, S., *Settling the optimal exponent relating sumsets and difference
  sets*, [arXiv:2607.27199](https://arxiv.org/abs/2607.27199) (2026).
-/

@[expose] public section

namespace Constant3d

/-- The exponent `C(A) = log σ(A) / log δ(A)` attached to a finite set `A` of integers, where
`σ(A) = |A + A| / |A|` and `δ(A) = |A - A| / |A|`. -/
noncomputable def sumDiffRatio (A : Finset ℤ) : ℝ :=
  Real.log ((A.image₂ (· + ·) A).card / (A.card : ℝ)) /
    Real.log ((A.image₂ (· - ·) A).card / (A.card : ℝ))

/-- **Tao's Optimization Constant 3d / single-set sum-difference exponent**:
$$C_{3d} = \sup_A \frac{\log \sigma(A)}{\log \delta(A)},$$
over all finite `A ⊆ ℤ` with `|A| ≥ 2` and `δ(A) > 1`. Restricting to subsets of `ℤ` does not
change the value, since finite subsets of an abelian group are Freiman-isomorphic to subsets
of `ℤ`. -/
@[optimization_constant "3d"]
noncomputable def C3d : ℝ :=
  sSup {c : ℝ | ∃ A : Finset ℤ, 2 ≤ A.card ∧ A.card < (A.image₂ (· - ·) A).card ∧
    c = sumDiffRatio A}

/-- The upper bound of Ruzsa [Ru96]: `σ(A) ≤ δ(A)²`, hence `C3d ≤ 2`. -/
@[category research solved, AMS 5]
theorem c3d_upper_bound : C3d ≤ 2 := by
  sorry

/-- The lower bound of Lin and Li [LiLi26]: explicit families have `C(A) → 2`, hence
`2 ≤ C3d`. -/
@[category research solved, AMS 5]
theorem c3d_lower_bound : (2 : ℝ) ≤ C3d := by
  sorry

/-- The single-set sum-difference exponent is exactly `2` [Ru96, LiLi26]. -/
@[category research solved, AMS 5]
theorem C3d_eq_two : C3d = 2 := le_antisymm c3d_upper_bound c3d_lower_bound

end Constant3d
