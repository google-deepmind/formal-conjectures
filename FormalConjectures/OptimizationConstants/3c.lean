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
# Tao's Optimization Constant 3c / 4-slope Kakeya-type sum-difference constant

*References:*
- [Tao's Optimization Constant 3c](https://teorth.github.io/optimizationproblems/constants/3c.html)
- [KT1999] Katz, N. H. and Tao, T., *Bounds on arithmetic projections, and applications to the
  Kakeya conjecture*, Math. Res. Lett. 6 (1999), 625--630.
- [L2015] Lemm, M., *New counterexamples for sums-differences*, Proc. Amer. Math. Soc. 143
  (2015), 3863--3868.
- [J2026] Jaswal, M., *Two-law entropy certificate for `C_3c`*, 2026.
  [Zenodo](https://doi.org/10.5281/zenodo.23289305)
-/

@[expose] public section

namespace Constant3c

/-- The partial sum set `A +_G B = {a + b : (a, b) ∈ G}`. -/
noncomputable def partialSum (G : Finset (ℝ × ℝ)) : Finset ℝ :=
  G.image fun p => p.1 + p.2

/-- The partial difference set `A -_G B = {a - b : (a, b) ∈ G}`. -/
noncomputable def partialDiff (G : Finset (ℝ × ℝ)) : Finset ℝ :=
  G.image fun p => p.1 - p.2

/-- The partial sum set `A +_G 2B = {a + 2b : (a, b) ∈ G}`. -/
noncomputable def partialSumTwo (G : Finset (ℝ × ℝ)) : Finset ℝ :=
  G.image fun p => p.1 + 2 * p.2

/-- **Tao's Optimization Constant 3c / 4-slope Kakeya-type sum-difference constant**: the
least exponent `c` such that
`|A -_G B| ≤ max(|A|, |B|, |A +_G B|, |A +_G 2B|)^c`
for all finite `A, B ⊆ ℝ` and all `G ⊆ A × B`. -/
@[optimization_constant "3c"]
noncomputable def C3c : ℝ :=
  sInf {c : ℝ | ∀ (A B : Finset ℝ) (G : Finset (ℝ × ℝ)), G ⊆ A.product B →
    ((partialDiff G).card : ℝ) ≤
      (((max (max (max A.card B.card) (partialSum G).card) (partialSumTwo G).card : ℕ)) : ℝ) ^ c}

/-- The lower bound `1.6748942113` (truncated from `1.674894211307116…`) of Jaswal [J2026]. -/
@[category research solved, AMS 5]
theorem c3c_lower_bound : (1.6748942113 : ℝ) ≤ C3c := by
  sorry

/-- The upper bound `2 - 1/4 = 7/4` of Katz and Tao [KT1999]. -/
@[category research solved, AMS 5]
theorem c3c_upper_bound : C3c ≤ 7 / 4 := by
  sorry

def c3c_eq.answer : ℝ := sorry

/-- What is the exact value of `C3c`? The known range is `1.6748942113 ≤ C3c ≤ 7/4`. -/
@[category research open, question value, AMS 5]
theorem c3c_eq : C3c = c3c_eq.answer := by
  sorry

end Constant3c
