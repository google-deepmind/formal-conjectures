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
public import FormalConjectures.Paper.StrongSensitivityConjecture

/-!
# Tao's Optimization Constant 37a / degree--sensitivity exponent

For a Boolean function `f : {0,1}^n → {0,1}` let `s(f)` be its maximum sensitivity (the
largest number of bits whose individual flip changes the value) and let `deg(f)` be the
degree of the unique multilinear polynomial over `ℝ` agreeing with `f` on `{0,1}^n`.

`C37a` is the supremum of `log s(f) / log deg(f)` over all Boolean functions of degree `> 1`.

The known range is `log_3 6 ≈ 1.63093 ≤ C37a ≤ 2`.

*References:*
- [Tao's Optimization Constant 37a](https://teorth.github.io/optimizationproblems/constants/37a.html)
- [NS1994] Nisan, N., Szegedy, M., *On the degree of Boolean functions as real
  polynomials*, Comput. Complexity 4 (1994), 301--313.
- [T2013] Tal, A., *Properties and applications of Boolean function composition*,
  ITCS 2013.
- [HKP2011] Hatami, P., Kulkarni, R., Pankratov, D., *Variations on the sensitivity
  conjecture*, ICS 2011; arXiv:1011.0354.
-/

@[expose] public section

namespace Constant37a

open Finset StrongSensitivityConjecture

/-- The Möbius coefficient of `f` at `S`, i.e. the coefficient of `∏_{i ∈ S} x_i` in the
multilinear polynomial representing `f`. -/
noncomputable def moebiusCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ℝ := by
  classical
  exact ∑ T ∈ S.powerset,
    (-1 : ℝ) ^ (S.card - T.card) * (if f (fun i => i ∈ T) then 1 else 0)

/-- The degree of the multilinear polynomial over `ℝ` that agrees with `f` on `{0,1}^n`:
the largest `|S|` with a nonzero Möbius coefficient. -/
noncomputable def degree {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (Fin n), S.card = k ∧ moebiusCoeff f S ≠ 0}

/-- **Tao's Optimization Constant 37a / degree--sensitivity exponent**: the supremum of
`log s(f) / log deg(f)` over all Boolean functions `f` (on at least two bits) of degree
greater than one. -/
@[optimization_constant "37a"]
noncomputable def C37 : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
    2 ≤ n ∧ 1 < degree f ∧
    r = Real.log (sensitivity f : ℝ) / Real.log (degree f : ℝ)}

/-- The lower bound `log_3 6 ≈ 1.63093` of [HKP2011]: the Kushilevitz function on `6` bits
has sensitivity `6` and degree `3`. -/
@[category research solved, AMS 68]
theorem c37_lower_bound : Real.log 6 / Real.log 3 ≤ C37 := by
  sorry

/-- The upper bound `2` of [NS1994]: `s(f) ≤ bs(f) ≤ deg(f)^2`, so
`log s(f) / log deg(f) ≤ 2` whenever `deg(f) > 1`. -/
@[category research solved, AMS 68]
theorem c37_upper_bound : C37 ≤ 2 := by
  sorry

def c37_eq.answer : ℝ := sorry

/-- What is the exact value of the degree--sensitivity exponent? The known range is
`log_3 6 ≤ C37 ≤ 2`. -/
@[category research open, question value, AMS 68]
theorem c37_eq : C37 = c37_eq.answer := by
  sorry

end Constant37a
