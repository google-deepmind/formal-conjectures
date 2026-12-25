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
# Integer values of $\tan(\arctan 1 + \arctan 2 + \cdots + \arctan n)$

*References:*
- [arxiv/2607.05739](https://arxiv.org/abs/2607.05739)
  **Integer values of $\tan(\arctan 1+\arctan 2+\cdots+\arctan n)$ are rare** by *Ken Ono*
- [AMM08] T. Amdeberhan, L. A. Medina, and V. H. Moll, *Arithmetical properties of a sequence
  arising from an arctangent sum*, J. Number Theory 128 (2008), no. 6, 1807-1846.
- [Ci08] J. Cilleruelo, *Squares in $(1^2+1)\cdots(n^2+1)$*, J. Number Theory 128 (2008),
  no. 8, 2488-2491.
- [TanArctan](https://github.com/AxiomMath/TanArctan), a Lean formalisation of the three
  results of [Ono26], MIT licensed. Its `P`, `A`, `B` and `x` are the definitions used
  here.
-/

@[expose] public section

open Finset

namespace Arxiv.«2607.05739»

/-- $Z_n = \prod_{k=1}^n (1 + ik)$, in the Gaussian integers. -/
def gaussProd (n : ℕ) : GaussianInt := ∏ k ∈ Finset.Icc 1 n, (⟨1, (k : ℤ)⟩ : GaussianInt)

/-- $A_n = \operatorname{Re} Z_n$. -/
def A (n : ℕ) : ℤ := (gaussProd n).re

/-- $B_n = \operatorname{Im} Z_n$. -/
def B (n : ℕ) : ℤ := (gaussProd n).im

/-- Appending the final Gaussian factor gives the product recurrence. -/
@[category API, AMS 11]
theorem gaussProd_succ (n : ℕ) :
    gaussProd (n + 1) = gaussProd n * (⟨1, ((n + 1 : ℕ) : ℤ)⟩ : GaussianInt) :=
  Finset.prod_Icc_succ_top (by omega) _

/-- The real-part recurrence for the Gaussian product. -/
@[category API, AMS 11]
theorem A_succ (n : ℕ) : A (n + 1) = A n - (n + 1) * B n := by
  simp [A, B, gaussProd_succ, Zsqrtd.re_mul]
  ring

/-- The imaginary-part recurrence for the Gaussian product. -/
@[category API, AMS 11]
theorem B_succ (n : ℕ) : B (n + 1) = B n + (n + 1) * A n := by
  simp [A, B, gaussProd_succ, Zsqrtd.im_mul]
  ring

/-- $x_n = \tan\left(\sum_{k=1}^n \arctan k\right) = B_n / A_n$. -/
noncomputable def x (n : ℕ) : ℚ := (B n : ℚ) / (A n : ℚ)

/-- $x_n$ takes an integer value.

Stated as $A_n \mid B_n$ rather than as `∃ m : ℤ, x n = m`, so that it still says the right
thing if $A_n$ were ever $0$. There $x_n$ is a pole of the tangent rather than an integer, but
`(B n : ℚ) / 0` is `0` in Lean and would count as one. The two agree whenever $A_n \neq 0$,
which holds for all positive $n$ by [AMM08, Corollary 2.7], and for $n=0$ by the empty product. -/
def IsIntegerValue (n : ℕ) : Prop := A n ∣ B n

instance (n : ℕ) : Decidable (IsIntegerValue n) := by unfold IsIntegerValue; infer_instance

/-- Away from a pole, the divisibility definition agrees with a rational integer value. -/
@[category API, AMS 11]
theorem isIntegerValue_iff_exists_intCast {n : ℕ} (hA : A n ≠ 0) :
    IsIntegerValue n ↔ ∃ m : ℤ, x n = (m : ℚ) := by
  have hAq : (A n : ℚ) ≠ 0 := by exact_mod_cast hA
  unfold IsIntegerValue x
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, (div_eq_iff hAq).mpr ?_⟩
    rw [hm]
    push_cast
    ring
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h := (div_eq_iff hAq).mp hm
    have h' : (B n : ℚ) = (A n : ℚ) * (m : ℚ) := by simpa [mul_comm] using h
    exact_mod_cast h'

/--
**Conjecture (Amdeberhan-Medina-Moll, 2008).** For every integer $n \geq 5$, the value
$$x_n = \tan(\arctan 1 + \arctan 2 + \cdots + \arctan n)$$
is not an integer.
-/
@[category research open, question, AMS 11]
theorem tan_arctan_sum_not_integer :
    ∀ n : ℕ, 5 ≤ n → ¬ IsIntegerValue n := by
  sorry

/-- The tangent addition step $x_{n+1} = \dfrac{x_n + (n + 1)}{1 - (n + 1) x_n}$, assuming
$A_n \neq 0$. Without this hypothesis Lean reads $x_n = B_n / 0$ as `0`, and the identity would
need a separate argument. -/
@[category API, AMS 11]
theorem x_succ_of_A_ne_zero (n : ℕ) (hA : A n ≠ 0) :
    x (n + 1) = (x n + (n + 1)) / (1 - (n + 1) * x n) := by
  have hZ : gaussProd (n + 1) = gaussProd n * ⟨1, ((n + 1 : ℕ) : ℤ)⟩ :=
    Finset.prod_Icc_succ_top (by omega) _
  have hA' : A (n + 1) = A n - (n + 1) * B n := by
    simp only [A, B, hZ, Zsqrtd.re_mul]
    push_cast
    ring
  have hB' : B (n + 1) = B n + (n + 1) * A n := by
    simp only [A, B, hZ, Zsqrtd.im_mul]
    push_cast
    ring
  have hAq : (A n : ℚ) ≠ 0 := by exact_mod_cast hA
  rw [x, x, hA', hB', ← div_div_div_cancel_right₀ hAq]
  congr 1
  · push_cast
    field_simp
  · push_cast
    field_simp

/-- $x_n$ satisfies $x_1 = 1$ and $x_n = \dfrac{x_{n-1} + n}{1 - n x_{n-1}}$, which is the
tangent addition formula.

This follows from `x_succ_of_A_ne_zero` once $A_n \neq 0$ is known. If $A_n = 0$, then
$\prod_{k=1}^n (1 + k^2) = B_n^2$ would be a square. Cilleruelo [Ci08] proved this happens only
for $n = 3$, and $A_3 = -10$. -/
@[category textbook, AMS 11]
theorem x_succ (n : ℕ) (hn : 1 ≤ n) :
    x (n + 1) = (x n + (n + 1)) / (1 - (n + 1) * x n) := by
  sorry

/-- $x_n$ is the tangent of the partial sum of arctangents it is named for. -/
@[category textbook, AMS 11]
theorem x_eq_tan_sum_arctan (n : ℕ) (hn : 1 ≤ n) :
    (x n : ℝ) = Real.tan (∑ k ∈ Finset.Icc 1 n, Real.arctan k) := by
  have _ := hn
  let R : ℝ := ∏ k ∈ Finset.Icc 1 n, Real.sqrt (1 + (k : ℝ) ^ 2)
  let θ : ℝ := ∑ k ∈ Finset.Icc 1 n, Real.arctan (k : ℝ)
  have hR : 0 < R := Finset.prod_pos fun k _ => Real.sqrt_pos.mpr (by positivity)
  have hcast : ((A n : ℂ) + (B n : ℂ) * Complex.I) =
      ∏ k ∈ Finset.Icc 1 n, ((1 : ℂ) + (k : ℂ) * Complex.I) := by
    have h1 : ∀ z : GaussianInt, ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = (z : ℂ) := fun z => by
      apply Complex.ext <;> simp
    rw [A, B, h1, gaussProd, map_prod]
    exact Finset.prod_congr rfl fun k _ => by apply Complex.ext <;> simp
  have hterm (k : ℕ) : ((1 : ℂ) + (k : ℂ) * Complex.I) =
      (Real.sqrt (1 + (k : ℝ) ^ 2) : ℂ) * Complex.exp ((Real.arctan (k : ℝ) : ℂ) * Complex.I) := by
    have hpos : (0 : ℝ) < Real.sqrt (1 + (k : ℝ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.natCast_re,
        Complex.I_re, Complex.natCast_im, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, add_zero, zero_mul, Real.cos_arctan]
      field_simp [hpos.ne']
    · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.natCast_re,
        Complex.I_im, Complex.natCast_im, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, add_zero, zero_add, mul_one, zero_mul, Complex.add_re, Complex.mul_re,
        sub_zero, Real.sin_arctan]
      field_simp [hpos.ne']
  have hprod : ((A n : ℂ) + (B n : ℂ) * Complex.I) =
      (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [hcast]
    calc ∏ k ∈ Finset.Icc 1 n, ((1 : ℂ) + (k : ℂ) * Complex.I)
        = ∏ k ∈ Finset.Icc 1 n,
            ((Real.sqrt (1 + (k : ℝ) ^ 2) : ℂ) * Complex.exp ((Real.arctan (k : ℝ) : ℂ) * Complex.I)) :=
          Finset.prod_congr rfl fun k _ => hterm k
      _ = (∏ k ∈ Finset.Icc 1 n, (Real.sqrt (1 + (k : ℝ) ^ 2) : ℂ)) *
            ∏ k ∈ Finset.Icc 1 n, Complex.exp ((Real.arctan (k : ℝ) : ℂ) * Complex.I) :=
          Finset.prod_mul_distrib
      _ = (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_sum, ← Finset.sum_mul]
          simp [R, θ]
  have hre : (A n : ℝ) = R * Real.cos θ := by
    simpa [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using
      congr_arg Complex.re hprod
  have him : (B n : ℝ) = R * Real.sin θ := by
    simpa [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using
      congr_arg Complex.im hprod
  rw [x, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, hre, him,
    mul_div_mul_left _ _ hR.ne', Real.tan_eq_sin_div_cos]

/-- $\omega_n = A_n^2 + B_n^2 = \prod_{k=1}^n (1 + k^2)$, the norm of $Z_n$. -/
def omega (n : ℕ) : ℕ := (A n).natAbs ^ 2 + (B n).natAbs ^ 2

/-- The squarefree kernel $K_n$ of $\omega_n$: the product of the primes dividing it to an
odd power, so `1` when there are none. -/
def kernel (n : ℕ) : ℕ :=
  ∏ p ∈ (omega n).primeFactors.filter (fun p => Odd ((omega n).factorization p)), p

/-- $a_n = \sum_{k=1}^n \arctan(1/k)$. -/
noncomputable def angleSum (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, Real.arctan (1 / (k : ℝ))

/-- The exceptional set $E = \{n \geq 5 : |x_n| > n/2 + 1\}$. An index with $A_n = 0$ is a
pole of the tangent rather than a large value, and is counted in, reading $|x_n|$ as infinite. -/
def exceptional : Set ℕ := {n | 5 ≤ n ∧ (A n = 0 ∨ ((n : ℚ) / 2 + 1 < |x n|))}

set_option linter.style.formal_proof_palomar false in
/--
An integer value is divisible in a way that forces it to be large: if $x_n = m$ then
$K_n \mid 1 + m^2$, and $|m| \geq \sqrt{K_n - 1}$ once $K_n > 1$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/AxiomMath/TanArctan/blob/5382d3c20ee3f30e2cbd84362eb07a7e93250348/output/solution.lean#L176"]
theorem kernel_dvd_of_eq_intCast {n : ℕ} (hn : 1 ≤ n) (hA : A n ≠ 0) {m : ℤ}
    (hx : x n = (m : ℚ)) :
    ((kernel n : ℤ) ∣ (1 + m ^ 2)) ∧
      (1 < kernel n → Real.sqrt ((kernel n : ℝ) - 1) ≤ |(m : ℝ)|) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Every exceptional index sits close to a multiple of $\pi/2$ in angle. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/AxiomMath/TanArctan/blob/5382d3c20ee3f30e2cbd84362eb07a7e93250348/output/solution.lean#L453"]
theorem exists_near_half_pi {n : ℕ} (hn : n ∈ exceptional) :
    ∃ j : ℤ, |angleSum n - (j : ℝ) * (Real.pi / 2)| < 2 / (n : ℝ) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- The exceptional indices are sparse: $\#(E \cap [1,N]) = O(\log N)$. This is the sense in
which integer values are rare, and it is what [Ono26] proves. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/AxiomMath/TanArctan/blob/5382d3c20ee3f30e2cbd84362eb07a7e93250348/output/solution.lean#L975"]
theorem exceptional_ncard_le : ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N : ℕ, N₀ ≤ N →
    ((exceptional ∩ Set.Icc 1 N).ncard : ℝ) ≤ C * Real.log N := by
  sorry

/-- The four integer values the conjecture leaves out. -/
@[category test, AMS 11]
theorem isIntegerValue_of_le_four :
    IsIntegerValue 1 ∧ IsIntegerValue 2 ∧ IsIntegerValue 3 ∧ IsIntegerValue 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- $x_1 = 1$, $x_2 = -3$, $x_3 = 0$, $x_4 = 4$. -/
@[category test, AMS 11]
theorem x_values : x 1 = 1 ∧ x 2 = -3 ∧ x 3 = 0 ∧ x 4 = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [x, A, B]; norm_num [gaussProd, Finset.prod_Icc_succ_top]

/-- The conjecture holds at the first few values it covers. -/
@[category test, AMS 11]
theorem not_isIntegerValue_of_mem_Icc_five_ten :
    ∀ n ∈ Finset.Icc 5 10, ¬ IsIntegerValue n := by
  decide

end Arxiv.«2607.05739»
