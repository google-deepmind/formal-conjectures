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
# Tao's Optimization Constant 3b / Kakeya-type sum-difference constant

*References:*
- [Tao's Optimization Constant 3b](https://teorth.github.io/optimizationproblems/constants/3b.html)
- [KT1999] Katz, N. H. and Tao, T., *Bounds on arithmetic projections, and applications to the
  Kakeya conjecture*, Math. Res. Lett. 6 (1999), 625--630.
- [L2015] Lemm, M., *New counterexamples for sums-differences*, Proc. Amer. Math. Soc. 143
  (2015), 3863--3868.
- [MI2026] Mosaic Intelligence, *13-point entropy certificate for `C_3b`*, 2026.
  [Zenodo](https://doi.org/10.5281/zenodo.20794135)
-/

@[expose] public section

namespace Constant3b

/-- The partial sum set `A +_G B = {a + b : (a, b) ∈ G}`. -/
noncomputable def partialSum (G : Finset (ℝ × ℝ)) : Finset ℝ :=
  G.image fun p => p.1 + p.2

/-- The partial difference set `A -_G B = {a - b : (a, b) ∈ G}`. -/
noncomputable def partialDiff (G : Finset (ℝ × ℝ)) : Finset ℝ :=
  G.image fun p => p.1 - p.2

/-- **Tao's Optimization Constant 3b / Kakeya-type sum-difference constant**: the least
exponent `c` such that `|A -_G B| ≤ max(|A|, |B|, |A +_G B|)^c` for all finite `A, B ⊆ ℝ`
and all `G ⊆ A × B`. -/
@[optimization_constant "3b"]
noncomputable def C3b : ℝ :=
  sInf {c : ℝ | ∀ (A B : Finset ℝ) (G : Finset (ℝ × ℝ)), G ⊆ A.product B →
    ((partialDiff G).card : ℝ) ≤
      (((max (max A.card B.card) (partialSum G).card : ℕ)) : ℝ) ^ c}

/-- The lower bound `1.77898884` of Mosaic Intelligence [MI2026]. -/
@[category research solved, AMS 5]
theorem c3b_lower_bound : (1.77898884 : ℝ) ≤ C3b := by
  sorry

/-- The upper bound `2 - 1/6 = 11/6` of Katz and Tao [KT1999]. -/
@[category research solved, AMS 5]
theorem c3b_upper_bound : C3b ≤ 11 / 6 := by
  sorry

def c3b_eq.answer : ℝ := sorry

/-- What is the exact value of `C3b`? The known range is `1.77898884 ≤ C3b ≤ 11/6`. -/
@[category research open, question value, AMS 5]
theorem c3b_eq : C3b = c3b_eq.answer := by
  sorry

end Constant3b
