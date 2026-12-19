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

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Coefficients of the exponential of a power series

For a power series `L` over `ℚ` with zero constant term, the coefficient of `X ^ m` in
`exp ∘ L = subst L (exp ℚ)` only involves the powers `L ^ d` with `d ≤ m`.

## Main declarations

- `PowerSeries.coeff_subst_exp`: the coefficient of `X ^ m` in `subst L (exp ℚ)` as a finite sum.
-/

@[expose] public section

namespace PowerSeries

/-- The coefficient of `X ^ m` in `exp ∘ L` is `∑_{d ≤ m} [X ^ m] L ^ d / d!` when `L` has zero
constant term. -/
theorem coeff_subst_exp {L : ℚ⟦X⟧} (hL : constantCoeff L = 0) (m : ℕ) :
    coeff m (subst L (exp ℚ)) =
      ∑ d ∈ Finset.range (m + 1), (d.factorial : ℚ)⁻¹ * coeff m (L ^ d) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hL)]
  obtain ⟨M, rfl⟩ := X_dvd_iff.mpr hL
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1)) ?_]
  · refine Finset.sum_congr rfl fun d _ => ?_
    simp [coeff_exp, smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    apply hd
    rw [mul_pow, coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]

end PowerSeries
