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
# Tao's Optimization Constant 10c / Spencer discrepancy constant

*References:*
- [Tao's Optimization Constant 10c](https://teorth.github.io/optimizationproblems/constants/10c.html)
- [Spe1985] Spencer, J., *Six standard deviations suffice*, Trans. Amer. Math. Soc. 289
  (1985), 679--706.
- [H2026] Y. H., *8 by 8 `{-1,0,1}`-matrix certificate for `C_10c` from the perfect `[7,4]`
  Hamming code*, 2026.
  [Verification notes](https://howiehwong.github.io/poolish/constants.html)
-/

@[expose] public section

namespace Constant10c

/-- The discrepancy of an `n × n` matrix `A`: the minimum over sign vectors
`ε ∈ {±1}^n` of `max_i |∑_j A i j * ε j|`. -/
noncomputable def discrepancy (n : ℕ) (A : Fin n → Fin n → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
    r = sSup (Set.range fun i : Fin n => |∑ j : Fin n, A i j * ε j|)}

/-- **Tao's Optimization Constant 10c / Spencer discrepancy constant**: the least `K` such
that `disc(A) ≤ K√n` for every `n` and every `n × n` matrix with entries in `[-1, 1]`,
equivalently the supremum of `disc(A)/√n` over all such matrices. -/
@[optimization_constant "10c"]
noncomputable def C10c : ℝ :=
  sSup {K : ℝ | ∃ (n : ℕ) (A : Fin n → Fin n → ℝ),
    (∀ i j, |A i j| ≤ 1) ∧ K = discrepancy n A / Real.sqrt n}

/-- The lower bound `5/√8 ≈ 1.7678` of the 8 × 8 `{-1,0,1}` matrix with exact discrepancy
`5` [H2026]. -/
@[category research solved, AMS 5]
theorem c10c_lower_bound : 5 / Real.sqrt 8 ≤ C10c := by
  sorry

/-- The upper bound `5.32` of Spencer [Spe1985] (usually reported as `6`). The tracker also
records the optimized `5.199` and an algorithmic `4.1√n + O(1)` bound. -/
@[category research solved, AMS 5]
theorem c10c_upper_bound : C10c ≤ 5.32 := by
  sorry

def c10c_eq.answer : ℝ := sorry

/-- What is the exact value of the Spencer discrepancy constant? The known range is
`5/√8 ≤ C10c ≤ 5.32`. -/
@[category research open, question value, AMS 5]
theorem c10c_eq : C10c = c10c_eq.answer := by
  sorry

end Constant10c
