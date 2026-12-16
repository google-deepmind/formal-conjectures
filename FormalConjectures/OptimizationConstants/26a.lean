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
# Tao's Optimization Constant 26a / Bohnenblust--Hille constant on the Boolean cube

For a function `f : {0,1}^n → ℝ` of degree at most `d`, the degree-`d` Bohnenblust--Hille
inequality bounds the `p_d`-norm of its Fourier coefficients, `p_d = 2d/(d+1)`, by a constant
times `‖f‖∞`. `C26a` is the supremum of these best constants over all `d ≥ 1`.

The known lower bound is `2`; no finite uniform upper bound is known.

*References:*
- [Tao's Optimization Constant 26a](https://teorth.github.io/optimizationproblems/constants/26a.html)
- [BH1931] Bohnenblust, H. F., Hille, E., *On the absolute convergence of Dirichlet series*,
  Ann. of Math. 32 (1931), 600--622.
- [DMP2019] Defant, A., Mastyło, M., Pérez, A., *On the Fourier spectrum of functions on
  Boolean cubes*, Math. Ann. 374 (2019), 653--680; arXiv:1706.03670.
- [ADGP2025] Arunachalam, S., Dutt, A., Escudero Gutiérrez, F., Palazuelos, C., *A
  cb-Bohnenblust--Hille inequality with constant one and its applications in learning theory*,
  Math. Ann. 392 (2025), 3367--3396.
-/

@[expose] public section

open scoped ENNReal

namespace Constant26a

/-- The sign encoding of a Boolean value. -/
noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The Walsh character `χ_S(x) = ∏_{i ∈ S} x_i`. -/
noncomputable def char {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

/-- The Fourier coefficient `f̂(S) = 2^{-n} ∑_x f(x) χ_S(x)`. -/
noncomputable def fourierCoeff {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x : Fin n → Bool, f x * char S x) / (Fintype.card (Fin n → Bool) : ℝ)

/-- The sup norm `‖f‖∞ = max_x |f(x)|`. -/
noncomputable def supNorm {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  sSup (Set.range fun x : Fin n → Bool => |f x|)

/-- The Bohnenblust--Hille ratio
`(∑_{|S| ≤ d} |f̂(S)|^{p_d})^{1/p_d} / ‖f‖∞` with `p_d = 2d/(d+1)`. -/
noncomputable def bhRatio (d n : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  let p : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ d),
      |fourierCoeff f S| ^ p) ^ (1 / p) / supNorm f

/-- **Tao's Optimization Constant 26a / Bohnenblust--Hille constant on the Boolean cube**:
the supremum over degrees `d ≥ 1` of the best constant in the degree-`d` Bohnenblust--Hille
inequality. The value is `∞` if no uniform bound exists. -/
@[optimization_constant "26a"]
noncomputable def C26a : ℝ≥0∞ :=
  ⨆ (d : ℕ) (n : ℕ) (f : (Fin n → Bool) → ℝ), ENNReal.ofReal (bhRatio (d + 1) n f)

/-- The lower bound `2` of [ADGP2025]: the degree-`d` address function attains
`2^{(d-1)/d}`, whose supremum over `d` is `2`. -/
@[category research solved, AMS 5]
theorem c26a_lower_bound : ENNReal.ofReal 2 ≤ C26a := by
  sorry

def c26a_eq.answer : ℝ≥0∞ := sorry

/-- What is the Boolean-cube Bohnenblust--Hille constant? Only the lower bound `2` is known;
no finite uniform upper bound is available (the best general estimate is subexponential
growth in `d`). -/
@[category research open, question value, AMS 5]
theorem c26a_eq : C26a = c26a_eq.answer := by
  sorry

end Constant26a
