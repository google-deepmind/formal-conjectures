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

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Zeros of Dirichlet `L`-functions and primitive characters

A Dirichlet `L`-function differs from that of its primitive character by finitely many Euler
factors $1 - \chi'(p) p^{-s}$, which do not vanish for $\operatorname{Re} s > 0$. So in that
half-plane the two `L`-functions have the same zeros. On the line $\operatorname{Re} s = 0$ the
Euler factors can vanish: for the trivial character mod $2$ this gives a zero at
$2 \pi i / \log 2$.
-/

@[expose] public section

open Complex

namespace DirichletCharacter

/-- For $\operatorname{Re} s > 0$ and $s \ne 1$, a zero of $L(\chi, s)$ is a zero of the
`L`-function of the primitive character of $\chi$. -/
theorem LFunction_primitiveCharacter_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {s : ℂ} (hz : χ.LFunction s = 0) (hs : 0 < s.re) (hs1 : s ≠ 1) :
    haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    χ.primitiveCharacter.LFunction s = 0 := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [← χ.changeLevel_primitiveCharacter, LFunction_changeLevel _ _ (.inr hs1)] at hz
  refine (mul_eq_zero.mp hz).resolve_right fun h ↦ ?_
  obtain ⟨p, hp, hp0⟩ := Finset.prod_eq_zero_iff.mp h
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
  have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos hp'.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have h1 : χ.primitiveCharacter p * (p : ℂ) ^ (-s) = 1 := by linear_combination -hp0
  have := congrArg norm h1
  rw [norm_mul, norm_one] at this
  nlinarith [norm_nonneg (χ.primitiveCharacter p), norm_nonneg ((p : ℂ) ^ (-s)),
    χ.primitiveCharacter.norm_le_one p]

/-- The `L`-function of the trivial character mod $2$ vanishes at $2 \pi i / \log 2$, a point
on the line $\operatorname{Re} s = 0$: there $L(\chi, s) = (1 - 2^{-s}) \zeta(s)$ and
$2^{-s} = 1$. -/
theorem LFunction_one_two_eq_zero :
    (1 : DirichletCharacter ℂ 2).LFunction (2 * Real.pi * I / Real.log 2) = 0 := by
  have hlog : (Real.log 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  have hs1 : 2 * Real.pi * I / Real.log 2 ≠ 1 := by
    intro h
    have := congrArg re h
    rw [div_ofReal_re] at this
    simp at this
  have hpow : (2 : ℂ) ^ (-(2 * Real.pi * I / Real.log 2)) = 1 := by
    have hl : log 2 = (Real.log 2 : ℂ) := by
      rw [ofReal_log zero_le_two]; norm_num
    rw [cpow_def_of_ne_zero two_ne_zero, hl,
      show (Real.log 2 : ℂ) * -(2 * Real.pi * I / Real.log 2) = -(2 * Real.pi * I) by
        field_simp]
    rw [exp_neg, exp_two_pi_mul_I, inv_one]
  rw [show (1 : DirichletCharacter ℂ 2).LFunction = LFunctionTrivChar 2 from rfl,
    LFunctionTrivChar_eq_mul_riemannZeta hs1, Nat.Prime.primeFactors Nat.prime_two,
    Finset.prod_singleton, Nat.cast_ofNat, hpow, sub_self, zero_mul]

end DirichletCharacter
