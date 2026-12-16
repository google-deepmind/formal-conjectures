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
# Tao's Optimization Constant 71a / Fourier Entropy-Influence constant

For a Boolean function `f : {0,1}^n → {0,1}`, let `H(f)` be the entropy of its squared Fourier
spectrum and `Inf(f)` its total influence. The constant `C71a` is the supremum of `H(f) / Inf(f)`
over all Boolean functions.

The Friedgut--Kalai conjecture is that `C71a` is finite; the best known lower bound is
`6.521845710923046575`.

*References:*
- [Tao's Optimization Constant 71a](https://teorth.github.io/optimizationproblems/constants/71a.html)
- [ODWZ2011] O'Donnell, R., Wright, J., Zhou, Y., *The Fourier entropy-influence conjecture
  for certain classes of Boolean functions*, APPROX/RANDOM 2011, LNCS, 330--341.
- [OT2013] O'Donnell, R., Tan, L.-Y., *A composition theorem for the Fourier entropy-influence
  conjecture*, ICALP 2013.
- [Num2026] Numeric certification of an explicit `18`-variable monotone function with
  `H/(Inf - 1) > 6.521845710923046575`, 2026.
-/

@[expose] public section

open scoped ENNReal

namespace Constant71a

/-- The sign encoding of a Boolean value. -/
noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The Walsh character `χ_S(x) = ∏_{i ∈ S} x_i`. -/
noncomputable def char {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

/-- The Fourier coefficient `f̂(S) = 2^{-n} ∑_x f(x) χ_S(x)`. -/
noncomputable def fourierCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ℝ :=
  (∑ x : Fin n → Bool, sgn (f x) * char S x) / (Fintype.card (Fin n → Bool) : ℝ)

/-- The base-2 logarithm. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- The spectral entropy `H(f̂²) = ∑_S f̂(S)² log₂(1/f̂(S)²)`. -/
noncomputable def spectralEntropy {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 * log2 (1 / (fourierCoeff f S) ^ 2)

/-- The total influence `Inf(f) = ∑_S f̂(S)² |S|`. -/
noncomputable def totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 * (S.card : ℝ)

/-- **Tao's Optimization Constant 71a / Fourier Entropy-Influence constant**: the supremum of
`H(f̂²) / Inf(f)` over all Boolean functions. The value is `∞` if the Friedgut--Kalai conjecture
fails. -/
@[optimization_constant "71a"]
noncomputable def C71 : ℝ≥0∞ :=
  ⨆ (p : Σ n, ((Fin n → Bool) → Bool)),
    ENNReal.ofReal (spectralEntropy p.2 / totalInfluence p.2)

/-- The lower bound `6.521845710923046575` of [Num2026], from an explicit balanced monotone
function on `18` variables (via the O'Donnell--Tan amplification rule). -/
@[category research solved, AMS 5]
theorem c71_lower_bound : ENNReal.ofReal (6.521845710923046575 : ℝ) < C71 := by
  sorry

/-- The Friedgut--Kalai Fourier Entropy-Influence conjecture: `C71a` is finite. -/
@[category research open, AMS 5]
theorem fourier_entropy_influence_conjecture : C71 ≠ ⊤ := by
  sorry

def c71_eq.answer : ℝ≥0∞ := sorry

/-- What is the Fourier Entropy-Influence constant? Only the lower bound
`C71a > 6.521845710923046575` is known; finiteness itself is open. -/
@[category research open, question value, AMS 5]
theorem c71_eq : C71 = c71_eq.answer := by
  sorry

end Constant71a
