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
# The three exponentials conjecture

The three exponentials conjecture predicts that a nonzero algebraic multiple cannot relate three
logarithms of algebraic numbers unless the product vanishes. In exponential form, if
$x_1, x_2, y \in \mathbb{C}^\times$ and $\gamma \in \overline{\mathbb{Q}}^\times$, then at least one of
$e^{x_1 y}$, $e^{x_2 y}$, and $e^{\gamma x_1 / x_2}$ is transcendental.

The conjecture implies that $e^{\pi^2}$ is transcendental. It is independent of the four
exponentials conjecture.

*References:*
- [Wa88] M. Waldschmidt, *On the transcendence methods of Gel'fond and Schneider in several
  variables*, in *New Advances in Transcendence Theory*, Cambridge Univ. Press, 1988, 375–398.
- [Wa00] M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren
  Math. Wiss. **326**, Springer, 2000, §11.3.
-/

@[expose] public section

open Complex

namespace ThreeExponentialsConjecture

/-- The exponential form of the three exponentials conjecture. -/
def ExponentialForm : Prop :=
  ∀ x₁ x₂ y γ : ℂ, x₁ ≠ 0 → x₂ ≠ 0 → y ≠ 0 → γ ≠ 0 → IsAlgebraic ℚ γ →
    Transcendental ℚ (exp (x₁ * y)) ∨ Transcendental ℚ (exp (x₂ * y)) ∨
      Transcendental ℚ (exp (γ * x₁ / x₂))

/-- The logarithmic form of the three exponentials conjecture. -/
def LogarithmicForm : Prop :=
  ∀ lam1 lam2 lam3 γ : ℂ, IsAlgebraic ℚ (exp lam1) → IsAlgebraic ℚ (exp lam2) →
    IsAlgebraic ℚ (exp lam3) → IsAlgebraic ℚ γ → γ ≠ 0 → lam1 * lam2 = γ * lam3 → lam1 * lam2 = 0

/--
The three exponentials conjecture, exponential form. For nonzero complex numbers `x₁`, `x₂`, `y`
and a nonzero algebraic number `γ`, at least one of `exp (x₁ * y)`, `exp (x₂ * y)`, and
`exp (γ * x₁ / x₂)` is transcendental.
-/
@[category research open, AMS 11]
theorem three_exponentials_conjecture :
    ∀ x₁ x₂ y γ : ℂ, x₁ ≠ 0 → x₂ ≠ 0 → y ≠ 0 → γ ≠ 0 → IsAlgebraic ℚ γ →
      Transcendental ℚ (exp (x₁ * y)) ∨ Transcendental ℚ (exp (x₂ * y)) ∨
        Transcendental ℚ (exp (γ * x₁ / x₂)) := by
  sorry

/--
The three exponentials conjecture, logarithmic form. If `exp lam1`, `exp lam2`, `exp lam3`, and `γ` are
algebraic, `γ ≠ 0`, and `lam1 * lam2 = γ * lam3`, then `lam1 * lam2 = 0`.
-/
@[category research open, AMS 11]
theorem three_exponentials_conjecture_log :
    ∀ lam1 lam2 lam3 γ : ℂ, IsAlgebraic ℚ (exp lam1) → IsAlgebraic ℚ (exp lam2) →
      IsAlgebraic ℚ (exp lam3) → IsAlgebraic ℚ γ → γ ≠ 0 → lam1 * lam2 = γ * lam3 →
        lam1 * lam2 = 0 := by
  sorry

/-- The exponential and logarithmic forms of the three exponentials conjecture are equivalent. -/
@[category test, AMS 11]
theorem three_exponentials_exp_iff_log : ExponentialForm ↔ LogarithmicForm := by
  constructor
  · intro hE lam1 lam2 lam3 γ h₁ h₂ h₃ hγ hγ0 hprod
    by_contra hne
    have hlam1 : lam1 ≠ 0 := fun h => hne (by simp [h])
    have hlam2 : lam2 ≠ 0 := fun h => hne (by simp [h])
    have hlam3 : lam3 ≠ 0 := by
      intro h
      apply hne
      rw [hprod, h, mul_zero]
    let x₁ := lam3
    let x₂ := lam1
    let y : ℂ := 1
    have hx₁ : x₁ ≠ 0 := hlam3
    have hx₂ : x₂ ≠ 0 := hlam1
    have hy : y ≠ 0 := one_ne_zero
    have hthird : γ * x₁ / x₂ = lam2 := by
      simp only [x₁, x₂]
      field_simp [hlam1]
      rw [← hprod, mul_comm]
    have := hE x₁ x₂ y γ hx₁ hx₂ hy hγ0 hγ
    rcases this with h | h | h
    · exact h (by simpa [x₁, y] using h₃)
    · exact h (by simpa [x₂, y] using h₁)
    · exact h (by simpa [hthird] using h₂)
  · intro hL x₁ x₂ y γ hx₁ hx₂ hy hγ0 hγ
    by_contra hnone
    push Not at hnone
    have hA1 : IsAlgebraic ℚ (exp (x₁ * y)) := not_not.mp hnone.1
    have hA2 : IsAlgebraic ℚ (exp (x₂ * y)) := not_not.mp hnone.2.1
    have hA3 : IsAlgebraic ℚ (exp (γ * x₁ / x₂)) := not_not.mp hnone.2.2
    let lam1 := x₂ * y
    let lam2 := γ * x₁ / x₂
    let lam3 := x₁ * y
    have hprod : lam1 * lam2 = γ * lam3 := by
      simp only [lam1, lam2, lam3]
      field_simp [hx₂]
    have hzero := hL lam1 lam2 lam3 γ hA2 hA3 hA1 hγ hγ0 hprod
    have : lam1 ≠ 0 := mul_ne_zero hx₂ hy
    have : lam2 ≠ 0 := div_ne_zero (mul_ne_zero hγ0 hx₁) hx₂
    exact (mul_ne_zero ‹lam1 ≠ 0› ‹lam2 ≠ 0›) hzero

/-- The logarithmic form implies that `exp (π ^ 2)` is transcendental. -/
@[category test, AMS 11]
theorem three_exponentials_implies_exp_pi_sq_transcendental (hL : LogarithmicForm) :
    Transcendental ℚ (exp ((Real.pi : ℂ) ^ 2)) := by
  intro halg
  let lam1 : ℂ := Complex.I * Real.pi
  let lam2 : ℂ := -(Complex.I * Real.pi)
  let lam3 : ℂ := (Real.pi : ℂ) ^ 2
  have hexp₁ : exp lam1 = -1 := by
    simp only [lam1, mul_comm Complex.I]
    exact exp_pi_mul_I
  have hexp₂ : exp lam2 = -1 := by
    have hexp₁' : exp (Complex.I * Real.pi) = -1 := by simpa [lam1] using hexp₁
    simp only [lam2, exp_neg, hexp₁']
    norm_num
  have hprod : lam1 * lam2 = (1 : ℂ) * lam3 := by
    simp only [lam1, lam2, lam3]
    ring_nf
    simp [Complex.I_sq]
  have hneg : IsAlgebraic ℚ (-1 : ℂ) := by
    simpa using isAlgebraic_intCast (R := ℚ) (A := ℂ) (-1)
  have hzero := hL lam1 lam2 lam3 1 (by simpa [hexp₁] using hneg)
    (by simpa [hexp₂] using hneg) halg isAlgebraic_one one_ne_zero hprod
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : lam1 * lam2 ≠ 0 := by
    simp only [lam1, lam2]
    refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero hpi) ?_
    exact neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hpi)
  exact this hzero

/-- The hypothesis `γ ≠ 0` is necessary in the exponential form. -/
@[category test, AMS 11]
theorem three_exponentials_requires_gamma_ne_zero :
    let x₁ : ℂ := 2 * Real.pi * Complex.I
    let x₂ : ℂ := 2 * Real.pi * Complex.I
    let y : ℂ := 1
    let γ : ℂ := 0
    x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ y ≠ 0 ∧ IsAlgebraic ℚ γ ∧
      IsAlgebraic ℚ (exp (x₁ * y)) ∧ IsAlgebraic ℚ (exp (x₂ * y)) ∧
        IsAlgebraic ℚ (exp (γ * x₁ / x₂)) := by
  intro x₁ x₂ y γ
  have hx : x₁ ≠ 0 := by
    simp only [x₁]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  refine ⟨hx, hx, one_ne_zero, isAlgebraic_zero, ?_, ?_, ?_⟩
  · simp only [x₁, y, mul_one]
    rw [show (2 * Real.pi * Complex.I : ℂ) = 2 * Real.pi * Complex.I from rfl, exp_two_pi_mul_I]
    exact isAlgebraic_one
  · simp only [x₂, y, mul_one, exp_two_pi_mul_I]
    exact isAlgebraic_one
  · simp only [γ, zero_mul, zero_div, exp_zero]
    exact isAlgebraic_one

/-- The hypothesis `y ≠ 0` is necessary in the exponential form. -/
@[category test, AMS 11]
theorem three_exponentials_requires_y_ne_zero :
    let x₁ : ℂ := 2 * Real.pi * Complex.I
    let x₂ : ℂ := 1
    let y : ℂ := 0
    let γ : ℂ := 1
    x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ γ ≠ 0 ∧ IsAlgebraic ℚ γ ∧
      IsAlgebraic ℚ (exp (x₁ * y)) ∧ IsAlgebraic ℚ (exp (x₂ * y)) ∧
        IsAlgebraic ℚ (exp (γ * x₁ / x₂)) := by
  intro x₁ x₂ y γ
  have hx₁ : x₁ ≠ 0 := by
    simp only [x₁]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  refine ⟨hx₁, one_ne_zero, one_ne_zero, isAlgebraic_one, ?_, ?_, ?_⟩
  · simp [y, exp_zero, isAlgebraic_one]
  · simp [y, exp_zero, isAlgebraic_one]
  · simp only [γ, x₁, x₂, one_mul, div_one, exp_two_pi_mul_I]
    exact isAlgebraic_one

/-- If `lam1 = 0` or `lam2 = 0`, then `lam1 * lam2 = 0`. -/
@[category test, AMS 11]
theorem three_exponentials_log_zero_of_eq_zero {lam1 lam2 : ℂ} (h : lam1 = 0 ∨ lam2 = 0) :
    lam1 * lam2 = 0 := by
  rcases h with h | h <;> simp [h]

end ThreeExponentialsConjecture
