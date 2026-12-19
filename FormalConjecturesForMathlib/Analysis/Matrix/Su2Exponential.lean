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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# SU(2) matrix-exponential closed form

For `M₂(ℂ)` and the su(2) generator combination
`Xc a b c = ![![c·i, a·i + b]; [a·i − b, −c·i]]`, this module locks the
algebraic and analytic engine behind
`exp(Xc) = cos s • 1 + (sin s / s) • Xc` with `s = √(a² + b² + c²)`:
every power of `Xc` is a scalar multiple of `1` (even powers) or of `Xc`
(odd powers), so the exponential series splits into the cosine and sine
series. This is the SU(2) special case of the general identity
`det (exp A) = exp (trace A)` (Mathlib TODO,
`Analysis/Normed/Algebra/MatrixExponential.lean`).

All results are fully proved (no axioms, no placeholder tactics).
`Matrix.frobeniusNormedRing` / `Matrix.frobeniusNormedAlgebra` are opted in
locally where the analysis layer needs them. -/

namespace Su2Exp

/-- The ambient matrix type: 2×2 complex matrices. -/
abbrev M := Matrix (Fin 2) (Fin 2) ℂ

/-- The su(2) generator combination `a·g₁ + b·g₂ + c·g₃`, written with
plain scalar multiplication (no `·`/smul) so the entries stay closed `ℂ`
literals. -/
abbrev Xc (a b c : ℝ) : M :=
  ![![((c : ℂ)) * Complex.I, ((a : ℂ)) * Complex.I + (b : ℂ)],
      ![((a : ℂ)) * Complex.I - (b : ℂ), -(((c : ℂ)) * Complex.I)]]

/-- The squared "length" of the su(2) coefficients: `S2 = a² + b² + c²`. -/
abbrev S2 (a b c : ℝ) := a * a + b * b + c * c

/-- `Xc^2 = -(a²+b²+c²)·1`: a closed scalar multiple of the identity,
proved entry by entry (no nested `!` wall). -/
theorem Xc_sq_scalar (a b c : ℝ) :
    Xc a b c * Xc a b c = (-(S2 a b c : ℂ)) • (1 : M) := by
  ext i j; fin_cases i
  · fin_cases j
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.one_apply]
      dsimp [Xc, S2]
      ring_nf
      have hI : (Complex.I : ℂ) ^ 2 = -1 := by norm_num
      rw [hI]
      ring_nf
      norm_cast
      ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.one_apply]
      dsimp [Xc, S2]
      ring_nf
  · fin_cases j
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.one_apply]
      dsimp [Xc, S2]
      ring_nf
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.one_apply]
      dsimp [Xc, S2]
      ring_nf
      have hI : (Complex.I : ℂ) ^ 2 = -1 := by norm_num
      rw [hI]
      ring_nf
      norm_cast
      ring

/-- A matrix right-multiplied by a scalar multiple of the unit matrix is
that scalar times the matrix (the unit matrix is central). -/
theorem right_smul_one (r : ℂ) (A : M) : A * (r • (1 : M)) = r • A := by
  ext i j; fin_cases i <;> fin_cases j
  <;> simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  <;> ring

/-- Even powers: `Xc^(2k) = (-(S2 : ℂ))^k · 1`. -/
theorem Xc_pow_even (a b c : ℝ) (k : ℕ) :
    (Xc a b c) ^ (2 * k) = ((-(S2 a b c : ℂ)) ^ k) • (1 : M) := by
  let r : ℂ := -(S2 a b c : ℂ)
  have hR : Xc a b c * Xc a b c = r • (1 : M) := by
    dsimp [r]
    exact Xc_sq_scalar a b c
  induction k with
  | zero =>
      rw [Nat.mul_zero, pow_zero, pow_zero, one_smul]
  | succ k ih =>
      have hstep : (Xc a b c) ^ (2 * (k + 1)) =
          (Xc a b c) ^ (2 * k) * ((Xc a b c) * (Xc a b c)) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, pow_two]
      rw [hstep, ih, hR]
      rw [right_smul_one r (r ^ k • (1 : M))]
      rw [smul_smul]
      rw [pow_succ r]
      ring_nf

/-- Odd powers: `Xc^(2k+1) = (-(S2 : ℂ))^k · Xc`. -/
theorem Xc_pow_odd (a b c : ℝ) (k : ℕ) :
    (Xc a b c) ^ (2 * k + 1) = ((-(S2 a b c : ℂ)) ^ k) • (Xc a b c) := by
  let r : ℂ := -(S2 a b c : ℂ)
  have hR : Xc a b c * Xc a b c = r • (1 : M) := by
    dsimp [r]
    exact Xc_sq_scalar a b c
  induction k with
  | zero =>
      rw [Nat.mul_zero, pow_one, pow_zero, one_smul]
  | succ k ih =>
      have hstep : (Xc a b c) ^ (2 * (k + 1) + 1) =
          (Xc a b c) ^ (2 * k + 1) * ((Xc a b c) * (Xc a b c)) := by
        rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring,
            pow_add, pow_two]
      rw [hstep, ih, hR]
      rw [right_smul_one r (r ^ k • Xc a b c)]
      rw [smul_smul]
      rw [pow_succ r]
      ring_nf

/-! ### The pure-algebra det brick: `det(p*I + q*Xc) = p^2 + q^2*S2`.
Closed-literal form (no `smul`, no `exp`). This is the algebraic
prerequisite for `det (exp Xc) = 1`: once the exp closed form
`exp Xc = cos s * 1 + (sin s / s) * Xc` (with `s = √S2`) is
available, this brick with `p = cos s`, `q = sin s / s` gives
`cos² s + (sin s / s)² * S2 = cos² s + sin² s = 1`.
It generalizes `Xc_det_S` (the `p = 0, q = 1` case). -/

/-- The closed-literal form of `p*I + q*Xc` as a `M`-valued matrix.
The top-level `abbrev` (typed `: M`) makes `det` act on an opaque
`def`, which lets `det_fin_two` (which rewrites `det ?A` for
`A : Matrix (Fin 2) (Fin 2) ℂ`) match: a bare matrix literal is
elaborated to a `Fin (Nat.succ 1)` row index at the `implicit`
transparency level, under which `det_fin_two`'s pattern does not
match the abbrev `M`. -/
abbrev su2Param (a b c p q : ℝ) : M :=
  ![![(p : ℂ) + (q : ℂ) * (c : ℂ) * Complex.I,
      (q : ℂ) * ((a : ℂ) * Complex.I + (b : ℂ))],
     ![(q : ℂ) * ((a : ℂ) * Complex.I - (b : ℂ)),
      (p : ℂ) - (q : ℂ) * (c : ℂ) * Complex.I]]

/-- `det (p*I + q*Xc) = p^2 + q^2*S2` for real `p q`, in closed-literal
form. The off-diagonal entries `q*(a*I ± b)` multiply to the negative
of the `(q*b)^2` part, while the two diagonal entries give the
`p^2 + (q*c)^2` part, and `I^2 = -1` collapses the remaining terms.
Generalizes `Xc_det_S` (`p = 0, q = 1`). -/
theorem det_su2_param (a b c p q : ℝ) :
    Matrix.det (su2Param a b c p q) = (p * p + q * q * S2 a b c : ℂ) := by
  rw [Matrix.det_fin_two]
  dsimp [su2Param, S2]
  ring_nf
  have hI : (Complex.I : ℂ) ^ 2 = -1 := by norm_num
  rw [hI]
  ring_nf
  norm_cast
  ring

/-! ### The exp-series term identities: even powers → `cos` series,
odd powers → `sin` series.
The pointwise term identities below turn the exp series on `Xc` into
the trigonometric series via the Frobenius-normed structure on `M`,
so the two halves can be summed and reassembled into the closed form.
-/

/-- `(s : ℂ) ^ (2 * k) = (S2 : ℂ) ^ k` when `s = √(S2)`. -/
theorem s_pow_sq (a b c : ℝ) (s : ℝ) (hs : s = Real.sqrt (S2 a b c)) (k : ℕ) :
    (s : ℂ) ^ (2 * k) = (S2 a b c : ℂ) ^ k := by
  rw [hs]
  have hpos : 0 ≤ S2 a b c := by dsimp [S2]; nlinarith
  have hsq : ((Real.sqrt (S2 a b c) : ℂ) ^ 2) = ((S2 a b c : ℂ)) := by
    norm_cast
    rw [Real.sq_sqrt hpos]
  rw [pow_mul, hsq]

/-- Even exp-series term: `((2k)!)⁻¹ • Xc^(2k) = ((-1)^k * s^(2k)) / (2k)! • 1`.
The even term of the exp series on `Xc` is a `cos`-series scalar times the
identity matrix, so the even half sums to `cos s * 1`. -/
theorem Xc_even_term (a b c : ℝ) (s : ℝ) (hs : s = Real.sqrt (S2 a b c)) (k : ℕ) :
    (((Nat.factorial (2 * k)) : ℂ)⁻¹) • (Xc a b c) ^ (2 * k) =
    ((((-1 : ℂ) ^ k * (s : ℂ) ^ (2 * k)) / (Nat.factorial (2 * k) : ℂ))) • (1 : M) := by
  rw [Xc_pow_even a b c k]
  rw [smul_smul]
  have hneg : (-(S2 a b c : ℂ)) ^ k = ((-1 : ℂ) ^ k * (S2 a b c : ℂ) ^ k) := by
    rw [show (-(S2 a b c : ℂ)) = (-1 : ℂ) * ((S2 a b c : ℂ)) by ring,
        mul_pow, neg_pow]
  rw [hneg]
  rw [show (S2 a b c : ℂ) ^ k = (s : ℂ) ^ (2 * k) from
    (s_pow_sq a b c s hs k).symm]
  congr 1
  rw [div_eq_mul_inv]
  ring

/-- Odd exp-series term: `((2k+1)!)⁻¹ • Xc^(2k+1) = ((-1)^k * s^(2k)) / (2k+1)! • Xc`.
Symmetric to `Xc_even_term`: the odd exp-series term is a `sin`-series
scalar (divided by `s`) times the generator `Xc`, so the odd half sums to
`(sin s / s) * Xc`. -/
theorem Xc_odd_term (a b c : ℝ) (s : ℝ) (hs : s = Real.sqrt (S2 a b c)) (k : ℕ) :
    (((Nat.factorial (2 * k + 1)) : ℂ)⁻¹) • (Xc a b c) ^ (2 * k + 1) =
    ((((-1 : ℂ) ^ k * (s : ℂ) ^ (2 * k)) / (Nat.factorial (2 * k + 1) : ℂ))) • (Xc a b c) := by
  rw [Xc_pow_odd a b c k]
  rw [smul_smul]
  have hneg : (-(S2 a b c : ℂ)) ^ k = ((-1 : ℂ) ^ k * (S2 a b c : ℂ) ^ k) := by
    rw [show (-(S2 a b c : ℂ)) = (-1 : ℂ) * ((S2 a b c : ℂ)) by ring,
        mul_pow, neg_pow]
  rw [hneg]
  rw [show (S2 a b c : ℂ) ^ k = (s : ℂ) ^ (2 * k) from
    (s_pow_sq a b c s hs k).symm]
  congr 1
  rw [div_eq_mul_inv]
  ring

attribute [local instance]
  Matrix.frobeniusNormedRing
  Matrix.frobeniusNormedAlgebra

/-- Even exp-series half on `Xc`: `∑' k, ((2k)!)⁻¹ • Xc^(2k) = cos s • 1`.
The even exp-series term equals a `cos`-series scalar times `1` (by
`Xc_even_term`), so the even half sums to `cos(s) · I`. -/
theorem Xc_even_hasSum (a b c : ℝ) (s : ℝ) (hs : s = Real.sqrt (S2 a b c)) :
    HasSum (fun k : ℕ => (((Nat.factorial (2 * k)) : ℂ)⁻¹) • (Xc a b c) ^ (2 * k))
      ((Real.cos s : ℂ) • (1 : M)) := by
  have hcs : HasSum (fun k : ℕ => ((-1 : ℂ) ^ k * (s : ℂ) ^ (2 * k)) / (Nat.factorial (2 * k) : ℂ))
      (Complex.cos (s : ℂ)) := Complex.hasSum_cos (s : ℂ)
  have hre : Complex.cos (s : ℂ) = (Real.cos s : ℂ) := by simp [Complex.ofReal_cos]
  rw [hre] at hcs
  have hM : HasSum (fun k : ℕ =>
      (((-1 : ℂ) ^ k * (s : ℂ) ^ (2 * k)) / (Nat.factorial (2 * k) : ℂ)) • (1 : M))
      ((Real.cos s : ℂ) • (1 : M)) :=
    HasSum.smul_const hcs (1 : M)
  have hpt : (fun k : ℕ =>
          (((Nat.factorial (2 * k)) : ℂ)⁻¹) • (Xc a b c) ^ (2 * k)) =
        (fun k : ℕ =>
          (((-1 : ℂ) ^ k * (s : ℂ) ^ (2 * k)) / (Nat.factorial (2 * k) : ℂ)) • (1 : M)) := by
    ext k
    rw [Xc_even_term a b c s hs k]
  exact hpt.symm ▸ hM

/-- Pure-ℂ scalar identity: `(1/s) * ((-1)^k * s^(2k+1) / (2k+1)!)
= (-1)^k * s^(2k) / (2k+1)!`, when `s ≠ 0`. This reindexes the odd
exp-series term into a `sin`-series scalar divided by `s`, entirely on the
complex side (no matrix, no Frobenius `whnf`). -/
theorem odd_scalar_id (s : ℂ) (hs : s ≠ 0) (k : ℕ) :
    (1 / s) * (((-1 : ℂ) ^ k * s ^ (2 * k + 1)) / (Nat.factorial (2 * k + 1) : ℂ)) =
    (((-1 : ℂ) ^ k * s ^ (2 * k)) / (Nat.factorial (2 * k + 1) : ℂ)) := by
  have h : s ^ (2 * k + 1) = s ^ (2 * k) * s := by rw [pow_succ]
  rw [h]
  field_simp [hs]

/-- Odd exp-series half on `Xc`: `∑' k, ((2k+1)!)⁻¹ • Xc^(2k+1) = (sin s / s) • Xc`.
The odd twin of `Xc_even_hasSum`: the odd half sums to `(sin s / s) • Xc`.
Together with `Xc_even_hasSum` and `exp_eq_tsum ℂ`, this assembles the
exp closed form `exp(Xc) = cos s • 1 + (sin s/s) • Xc`. -/
theorem Xc_odd_hasSum (a b c : ℝ) (s : ℝ) (hs : s = Real.sqrt (S2 a b c)) (hpos : 0 < s) :
    HasSum (fun k : ℕ => (((Nat.factorial (2 * k + 1)) : ℂ)⁻¹) • (Xc a b c) ^ (2 * k + 1))
      (((Real.sin s / s) : ℂ) • (Xc a b c)) := by
  let sc : ℂ := (1 / s : ℂ)
  have hs0 : (s : ℂ) ≠ 0 := by norm_cast; exact hpos.ne'
  -- [1] sin series in ℂ (limit `Complex.sin (s:ℂ)`)
  have hsin : HasSum (fun k : ℕ =>
      ((-1 : ℂ) ^ k * (s : ℂ) ^ (2 * k + 1)) / (Nat.factorial (2 * k + 1) : ℂ))
      (Complex.sin (s : ℂ)) :=
    Complex.hasSum_sin (s : ℂ)
  have hre : Complex.sin (s : ℂ) = (Real.sin s : ℂ) := by simp [Complex.ofReal_sin]
  rw [hre] at hsin
  -- [2] scale every term by the constant `1/s` (in ℂ)
  have hdiv : HasSum (fun k : ℕ =>
      sc * (((-1 : ℂ) ^ k * (s : ℂ) ^ (2 * k + 1)) / (Nat.factorial (2 * k + 1) : ℂ)))
      (sc * (Real.sin s : ℂ)) :=
    HasSum.const_smul sc hsin
  -- [3] lift the ℂ coefficient onto the matrix `Xc`
  have hM : HasSum (fun k : ℕ =>
      (sc * (((-1 : ℂ) ^ k * (s : ℂ) ^ (2 * k + 1)) / (Nat.factorial (2 * k + 1) : ℂ))) • (Xc a b c))
      ((sc * (Real.sin s : ℂ)) • (Xc a b c)) :=
    HasSum.smul_const hdiv (Xc a b c)
  -- [4] pointwise bridge: exp-series odd term = `(sc · [sin-term]) • Xc`.
  have hpt : (fun k : ℕ =>
          (((Nat.factorial (2 * k + 1)) : ℂ)⁻¹) • (Xc a b c) ^ (2 * k + 1)) =
        (fun k : ℕ =>
          (sc * (((-1 : ℂ) ^ k * (s : ℂ) ^ (2 * k + 1)) / (Nat.factorial (2 * k + 1) : ℂ))) • (Xc a b c)) := by
    ext k
    rw [Xc_odd_term a b c s hs k]
    rw [show (((-1 : ℂ) ^ k * (s : ℂ) ^ (2 * k)) / (Nat.factorial (2 * k + 1) : ℂ)) =
          sc * (((-1 : ℂ) ^ k * (s : ℂ) ^ (2 * k + 1)) / (Nat.factorial (2 * k + 1) : ℂ))
      from by
        dsimp [sc]
        rw [← odd_scalar_id (s : ℂ) hs0 k]]
  -- [5] limit: `(sc · sin s) • Xc = ((sin s / s) • Xc)` (coefficient in ℂ)
  have hlim : ((sc * (Real.sin s : ℂ)) • (Xc a b c)) =
              (((Real.sin s / s) : ℂ) • (Xc a b c)) := by
    rw [show sc * (Real.sin s : ℂ) = (Real.sin s / s : ℂ)
      from by
        dsimp [sc]
        ring_nf]
  exact hlim ▸ hpt.symm ▸ hM

/-! ### The exp closed form on `Xc`.
The last brick: assemble the two `HasSum` halves with `HasSum.even_add_odd`
and the ℂ exponential series identity `exp_eq_tsum`. -/

/-- The exp closed form: `exp(Xc) = cos(s) • 1 + (sin(s)/s) • Xc` in the
ℂ-smul (complex-coefficient) form, where `s = √(S2)` and `exp` is the
matrix exponential under the Frobenius norm. -/
theorem su2ExpClosedXc (a b c : ℝ) (h : 0 < S2 a b c) :
    NormedSpace.exp (Xc a b c) =
    ((Real.cos (Real.sqrt (S2 a b c)) : ℂ) • (1 : M)) +
    ((Real.sin (Real.sqrt (S2 a b c)) / Real.sqrt (S2 a b c) : ℂ) • (Xc a b c)) := by
  let s := Real.sqrt (S2 a b c)
  let hpos : 0 < s := Real.sqrt_pos.mpr h
  let hev := Xc_even_hasSum a b c s rfl
  let hodd := Xc_odd_hasSum a b c s rfl hpos
  let hfull : HasSum (fun n : ℕ => (((Nat.factorial n) : ℂ)⁻¹) • (Xc a b c) ^ n)
      ((Real.cos s : ℂ) • (1 : M) + ((Real.sin s / s : ℂ) • (Xc a b c))) :=
    HasSum.even_add_odd hev hodd
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp
  exact hfull.tsum_eq

end Su2Exp
