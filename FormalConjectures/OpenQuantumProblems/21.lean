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
# Open Quantum Problem 21: Bell violation by tensoring

**Problem:** Can one find bipartite density operators $\rho_1, \rho_2$, neither of which violates
any CHSH Bell inequality, with the property that $\rho_1 \otimes \rho_2$ does?

For a bipartite state $\rho$ on $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$, its maximal CHSH
value is
$$\beta_{\mathrm{CHSH}}(\rho) = \sup_{A_0, A_1, B_0, B_1}
  \operatorname{tr}\!\big(\rho\,(A_0 \otimes B_0 + A_0 \otimes B_1
    + A_1 \otimes B_0 - A_1 \otimes B_1)\big),$$
where $A_0, A_1$ and $B_0, B_1$ range over local dichotomic observables ($A_x^\dagger = A_x$,
$A_x^2 = I$ and $B_y^\dagger = B_y$, $B_y^2 = I$). Since replacing $(A_0, A_1)$ by $(-A_0, -A_1)$
or permuting settings preserves the set of admissible observables,
$\beta_{\mathrm{CHSH}}(\rho) \le 2$ expresses that $\rho$ violates no CHSH inequality, while
$\beta_{\mathrm{CHSH}}(\rho) > 2$ expresses a CHSH violation. By Tsirelson's bound [Ci80],
$\beta_{\mathrm{CHSH}}(\rho) \le 2\sqrt{2}$ for every state $\rho$
(`bell_violation_by_tensoring.variants.tsirelson_bound`).

For two bipartite states $\rho_1$ on $A_1 \otimes B_1$ and $\rho_2$ on $A_2 \otimes B_2$, their
tensor product $\rho_1 \otimes \rho_2$ is viewed as a bipartite state across the cut
$(A_1 \otimes A_2) \otimes (B_1 \otimes B_2)$, allowing joint local measurements on $A_1 A_2$ and
on $B_1 B_2$.

**Status: solved (affirmative).** Navascués and Vértesi [NV11] answered Problem 21 affirmatively
by constructing two two-qubit states $\rho_1, \rho_2$ on $\mathbb{C}^2 \otimes \mathbb{C}^2$ that
admit $2$-symmetric extensions on opposite subsystems, so by Terhal–Doherty–Schwab [TDS03] no
number of copies $\rho_1^{\otimes N}$ or $\rho_2^{\otimes N}$ violates any two-setting Bell
inequality (in particular $\beta_{\mathrm{CHSH}}(\rho_1) \le 2$ and
$\beta_{\mathrm{CHSH}}(\rho_2) \le 2$), yet
$\beta_{\mathrm{CHSH}}(\rho_1 \otimes \rho_2) \ge 2.023 > 2$. They also constructed from any such
pair a single CHSH-local state $\rho$ (in dimension $4 \times 4$, or a symmetric one in dimension
$8 \times 8$) whose two-copy state $\rho \otimes \rho$ violates CHSH
(`bell_violation_by_tensoring.variants.identical_copies`).

Related results on activation of quantum nonlocality in networks and superactivation of Bell
nonlocality were obtained by Cavalcanti, Almeida, Scarani and Acín [CASA11] and Palazuelos [Pa12].

*References:*
- Open Quantum Problems, Problem 21:
  <https://oqp.iqoqi.oeaw.ac.at/bell-violation-by-tensoring>
- Formal Conjectures issue #3436:
  <https://github.com/google-deepmind/formal-conjectures/issues/3436>
- [CHSH69] J. F. Clauser, M. A. Horne, A. Shimony and R. A. Holt,
  *Proposed experiment to test local hidden-variable theories*,
  Phys. Rev. Lett. 23, 880–884 (1969),
  [DOI](https://doi.org/10.1103/PhysRevLett.23.880).
- [Ci80] B. S. Cirel'son, *Quantum generalizations of Bell's inequality*,
  Lett. Math. Phys. 4, 93–100 (1980),
  [DOI](https://doi.org/10.1007/BF00417500).
- [TDS03] B. M. Terhal, A. C. Doherty and D. Schwab,
  *Local hidden variable theories for quantum states*,
  Phys. Rev. Lett. 90, 157903 (2003),
  [arXiv:quant-ph/0210053](https://arxiv.org/abs/quant-ph/0210053).
- [KW05] O. Krueger and R. F. Werner,
  *Some open problems in quantum information theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166).
- [CASA11] D. Cavalcanti, M. L. Almeida, V. Scarani and A. Acín,
  *Quantum networks reveal quantum nonlocality*,
  Nat. Commun. 2, 184 (2011),
  [arXiv:1010.0900](https://arxiv.org/abs/1010.0900).
- [NV11] M. Navascués and T. Vértesi,
  *Activation of non-local quantum resources*,
  Phys. Rev. Lett. 106, 060403 (2011),
  [arXiv:1010.5191](https://arxiv.org/abs/1010.5191).
- [Pa12] C. Palazuelos, *Superactivation of quantum nonlocality*,
  Phys. Rev. Lett. 109, 190401 (2012),
  [arXiv:1205.3118](https://arxiv.org/abs/1205.3118).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem21

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A dichotomic observable is a Hermitian matrix squaring to the identity
(spectrum in `{-1, 1}`). -/
def IsDichotomicObservable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Prop :=
  A.IsHermitian ∧ A * A = 1

/-- The CHSH Bell operator
$A_0 \otimes B_0 + A_0 \otimes B_1 + A_1 \otimes B_0 - A_1 \otimes B_1$. -/
def chshOperator {A B : Type*} (A₀ A₁ : Matrix A A ℂ) (B₀ B₁ : Matrix B B ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁

/-- The maximal CHSH value $\beta_{\mathrm{CHSH}}(\rho)$ of a bipartite state $\rho$, defined as
the supremum of $\operatorname{Re} \operatorname{tr}(\rho B)$ over all CHSH operators $B$ built
from local dichotomic observables. -/
noncomputable def chshValue {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ (A₀ A₁ : Matrix A A ℂ) (B₀ B₁ : Matrix B B ℂ),
    IsDichotomicObservable A₀ ∧ IsDichotomicObservable A₁ ∧
    IsDichotomicObservable B₀ ∧ IsDichotomicObservable B₁ ∧
    r = (ρ * chshOperator A₀ A₁ B₀ B₁).trace.re}

/-- The tensor product of two bipartite operators $\rho_1$ on $A_1 \otimes B_1$ and $\rho_2$ on
$A_2 \otimes B_2$, regrouped across the bipartite cut
$(A_1 \otimes A_2) \otimes (B_1 \otimes B_2)$. -/
def bipartiteTensor {A₁ B₁ A₂ B₂ : Type*}
    (ρ₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (ρ₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ :=
  let e : (A₁ × A₂) × (B₁ × B₂) → (A₁ × B₁) × (A₂ × B₂) :=
    fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))
  (ρ₁ ⊗ₖ ρ₂).submatrix e e

/-! ### Basic API and sanity checks -/

/-- The identity matrix is a dichotomic observable. -/
@[category test, AMS 15 81]
theorem isDichotomicObservable_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsDichotomicObservable (1 : Matrix ι ι ℂ) :=
  ⟨Matrix.isHermitian_one, Matrix.mul_one 1⟩

/-- Negating a dichotomic observable yields a dichotomic observable. -/
@[category API, AMS 15 81]
theorem IsDichotomicObservable.neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsDichotomicObservable A) : IsDichotomicObservable (-A) :=
  ⟨hA.1.neg, by simp [hA.2]⟩

/-- Negating Alice's observables negates the CHSH operator, so the set of CHSH expectations is
symmetric about `0`. -/
@[category test, AMS 15 81]
theorem chshOperator_neg_left {A B : Type*}
    (A₀ A₁ : Matrix A A ℂ) (B₀ B₁ : Matrix B B ℂ) :
    chshOperator (-A₀) (-A₁) B₀ B₁ = -chshOperator A₀ A₁ B₀ B₁ := by
  ext i j
  simp only [chshOperator, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.kroneckerMap_apply]
  ring

/-- The CHSH operator formed from Hermitian local observables is Hermitian. -/
@[category API, AMS 15 81]
theorem chshOperator_isHermitian {A B : Type*}
    {A₀ A₁ : Matrix A A ℂ} {B₀ B₁ : Matrix B B ℂ}
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian) :
    (chshOperator A₀ A₁ B₀ B₁).IsHermitian := by
  have hk : ∀ {X : Matrix A A ℂ} {Y : Matrix B B ℂ},
      X.IsHermitian → Y.IsHermitian → (X ⊗ₖ Y).IsHermitian := fun hX hY => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hX.eq, hY.eq]
  exact (((hk hA₀ hB₀).add (hk hA₀ hB₁)).add (hk hA₁ hB₀)).sub (hk hA₁ hB₁)

/-- The bipartite tensor product of two density matrices is a density matrix. -/
@[category API, AMS 15 81]
theorem isDensityMatrix_bipartiteTensor {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
    {ρ₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ}
    {ρ₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂) :
    IsDensityMatrix (bipartiteTensor ρ₁ ρ₂) := by
  refine ⟨(h₁.1.kronecker h₂.1).submatrix _, ?_⟩
  let e : (A₁ × A₂) × (B₁ × B₂) ≃ (A₁ × B₁) × (A₂ × B₂) :=
    { toFun := fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))
      invFun := fun y => ((y.1.1, y.2.1), (y.1.2, y.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have htr : (bipartiteTensor ρ₁ ρ₂).trace = (ρ₁ ⊗ₖ ρ₂).trace := by
    simpa [bipartiteTensor, Matrix.trace, Matrix.diag, e] using
      Equiv.sum_comp e (fun y => (ρ₁ ⊗ₖ ρ₂) y y)
  rw [htr, Matrix.trace_kronecker, h₁.2, h₂.2, mul_one]

@[category API, AMS 15 81]
private theorem trace_mul_conjTranspose_mul_self_nonneg {ι : Type*} [Fintype ι]
    {ρ X : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ (ρ * (Xᴴ * X)).trace.re ∧ (ρ * (Xᴴ * X)).trace.im = 0 := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have h := (hρ.mul_mul_conjTranspose_same X).trace_nonneg
  exact ⟨(Complex.nonneg_iff.mp h).1, (Complex.nonneg_iff.mp h).2.symm⟩

/-- Every CHSH expectation value on a density matrix satisfies Tsirelson's upper bound
$2\sqrt{2}$, proved via the sum-of-squares identity
$X^\dagger X + Y^\dagger Y = 4 I - \sqrt{2}\,B_{\mathrm{CHSH}}$. -/
@[category API, AMS 15 47 81]
theorem chshExpectation_le_tsirelson {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {ρ : Matrix (A × B) (A × B) ℂ}
    {A₀ A₁ : Matrix A A ℂ} {B₀ B₁ : Matrix B B ℂ}
    (hρ : IsDensityMatrix ρ)
    (hA₀ : IsDichotomicObservable A₀) (hA₁ : IsDichotomicObservable A₁)
    (hB₀ : IsDichotomicObservable B₀) (hB₁ : IsDichotomicObservable B₁) :
    (ρ * chshOperator A₀ A₁ B₀ B₁).trace.re ≤ 2 * Real.sqrt 2 := by
  let s : ℝ := Real.sqrt 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : (s : ℂ) * (s : ℂ) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  let c : ℂ := ((s : ℂ))⁻¹
  have hc_ne : (s : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
  have hc_sq : c * c = (2 : ℂ)⁻¹ := by
    simp only [c, ← mul_inv, hs_sq]
  have hcs : c * (s : ℂ) = 1 := inv_mul_cancel₀ hc_ne
  let I_A : Matrix A A ℂ := 1
  let I_B : Matrix B B ℂ := 1
  let X : Matrix (A × B) (A × B) ℂ :=
    A₀ ⊗ₖ I_B - c • (I_A ⊗ₖ B₀ + I_A ⊗ₖ B₁)
  let Y : Matrix (A × B) (A × B) ℂ :=
    A₁ ⊗ₖ I_B - c • (I_A ⊗ₖ B₀ - I_A ⊗ₖ B₁)
  have hc_star : star c = c := by simp [c]
  have hX_herm : Xᴴ = X := by
    simp only [X, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_kronecker, hc_star, hA₀.1.eq, hB₀.1.eq, hB₁.1.eq,
      Matrix.conjTranspose_one, I_A, I_B]
  have hY_herm : Yᴴ = Y := by
    simp only [Y, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_kronecker, hc_star, hA₁.1.eq, hB₀.1.eq, hB₁.1.eq,
      Matrix.conjTranspose_one, I_A, I_B]
  have hSOS : Xᴴ * X + Yᴴ * Y =
      (4 : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) -
        (s : ℂ) • chshOperator A₀ A₁ B₀ B₁ := by
    rw [hX_herm, hY_herm]
    have h2c : (2 : ℂ) * c = (s : ℂ) := by
      calc (2 : ℂ) * c = (s : ℂ) * (s : ℂ) * c := by rw [hs_sq]
        _ = (s : ℂ) * (c * (s : ℂ)) := by ring
        _ = (s : ℂ) := by rw [hcs, mul_one]
    have hX2 : X * X =
        (2 : ℂ) • (I_A ⊗ₖ I_B) - (s : ℂ) • (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁) +
          (2 : ℂ)⁻¹ • (I_A ⊗ₖ (B₀ * B₁) + I_A ⊗ₖ (B₁ * B₀)) := by
      simp only [X, sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
        ← Matrix.mul_kronecker_mul, hA₀.2, hB₀.2, hB₁.2, mul_one, one_mul, I_A, I_B]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -((A₀ ⊗ₖ B₀) i j + (A₀ ⊗ₖ B₁) i j) * h2c +
        (2 * ((1 : Matrix A A ℂ) ⊗ₖ (1 : Matrix B B ℂ)) i j +
          ((1 : Matrix A A ℂ) ⊗ₖ (B₀ * B₁)) i j +
          ((1 : Matrix A A ℂ) ⊗ₖ (B₁ * B₀)) i j) * hc_sq
    have hY2 : Y * Y =
        (2 : ℂ) • (I_A ⊗ₖ I_B) - (s : ℂ) • (A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁) -
          (2 : ℂ)⁻¹ • (I_A ⊗ₖ (B₀ * B₁) + I_A ⊗ₖ (B₁ * B₀)) := by
      simp only [Y, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        ← Matrix.mul_kronecker_mul, hA₁.2, hB₀.2, hB₁.2, mul_one, one_mul, I_A, I_B]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -((A₁ ⊗ₖ B₀) i j - (A₁ ⊗ₖ B₁) i j) * h2c +
        (2 * ((1 : Matrix A A ℂ) ⊗ₖ (1 : Matrix B B ℂ)) i j -
          ((1 : Matrix A A ℂ) ⊗ₖ (B₀ * B₁)) i j -
          ((1 : Matrix A A ℂ) ⊗ₖ (B₁ * B₀)) i j) * hc_sq
    rw [hX2, hY2]
    have h1 : (I_A ⊗ₖ I_B : Matrix (A × B) (A × B) ℂ) = 1 := Matrix.one_kronecker_one
    rw [h1]
    ext i j
    simp only [chshOperator, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hnnX := (trace_mul_conjTranspose_mul_self_nonneg (X := X) hρ.1).1
  have hnnY := (trace_mul_conjTranspose_mul_self_nonneg (X := Y) hρ.1).1
  have hsum : 0 ≤ (ρ * (Xᴴ * X + Yᴴ * Y)).trace.re := by
    rw [mul_add, Matrix.trace_add, Complex.add_re]
    linarith
  rw [hSOS, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, hρ.2] at hsum
  simp only [Complex.sub_re, smul_eq_mul, mul_one, Complex.re_ofNat, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hsum
  have h4 : 4 = s * (2 * s) := by
    have : s * s = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  nlinarith

/-- Tsirelson's bound [Ci80]: for every bipartite density matrix $\rho$, the maximal CHSH value
satisfies $\beta_{\mathrm{CHSH}}(\rho) \le 2\sqrt{2}$. -/
@[category textbook, AMS 15 47 81]
theorem bell_violation_by_tensoring.variants.tsirelson_bound
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    chshValue ρ ≤ 2 * Real.sqrt 2 := by
  refine csSup_le ?_ ?_
  · exact ⟨(ρ * chshOperator 1 1 1 1).trace.re, 1, 1, 1, 1,
      isDichotomicObservable_one, isDichotomicObservable_one,
      isDichotomicObservable_one, isDichotomicObservable_one, rfl⟩
  · rintro r ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, rfl⟩
    exact chshExpectation_le_tsirelson hρ hA₀ hA₁ hB₀ hB₁

/-- Every bipartite density matrix achieves a CHSH value of at least `2` (attained by taking all
four local observables equal to the identity). -/
@[category API, AMS 15 81]
theorem two_le_chshValue {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    2 ≤ chshValue ρ := by
  have hbdd : BddAbove {r : ℝ | ∃ (A₀ A₁ : Matrix A A ℂ) (B₀ B₁ : Matrix B B ℂ),
      IsDichotomicObservable A₀ ∧ IsDichotomicObservable A₁ ∧
      IsDichotomicObservable B₀ ∧ IsDichotomicObservable B₁ ∧
      r = (ρ * chshOperator A₀ A₁ B₀ B₁).trace.re} := by
    refine ⟨2 * Real.sqrt 2, ?_⟩
    rintro r ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, rfl⟩
    exact chshExpectation_le_tsirelson hρ hA₀ hA₁ hB₀ hB₁
  have hval : (ρ * chshOperator (1 : Matrix A A ℂ) 1 (1 : Matrix B B ℂ) 1).trace.re = 2 := by
    have hop : chshOperator (1 : Matrix A A ℂ) 1 (1 : Matrix B B ℂ) 1 = (2 : ℂ) • 1 := by
      simp only [chshOperator, Matrix.one_kronecker_one]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hop, Matrix.mul_smul, mul_one, Matrix.trace_smul, hρ.2]
    simp
  rw [← hval]
  exact le_csSup hbdd ⟨1, 1, 1, 1, isDichotomicObservable_one, isDichotomicObservable_one,
    isDichotomicObservable_one, isDichotomicObservable_one, rfl⟩

@[category API, AMS 15 81]
private theorem expectation_dichotomic_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ A : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hA : IsDichotomicObservable A) :
    -1 ≤ (ρ * A).trace.re ∧ (ρ * A).trace.re ≤ 1 ∧ (ρ * A).trace.im = 0 := by
  have hsub : (1 - A)ᴴ * (1 - A) = (2 : ℂ) • (1 - A) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA.1.eq]
    simp only [sub_mul, mul_sub, mul_one, one_mul, hA.2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hadd : (1 + A)ᴴ * (1 + A) = (2 : ℂ) • (1 + A) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hA.1.eq]
    simp only [add_mul, mul_add, mul_one, one_mul, hA.2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h1 := trace_mul_conjTranspose_mul_self_nonneg (X := 1 - A) hρ.1
  have h2 := trace_mul_conjTranspose_mul_self_nonneg (X := 1 + A) hρ.1
  rw [hsub, Matrix.mul_smul, mul_sub, mul_one, Matrix.trace_smul, Matrix.trace_sub, hρ.2] at h1
  rw [hadd, Matrix.mul_smul, mul_add, mul_one, Matrix.trace_smul, Matrix.trace_add, hρ.2] at h2
  simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.sub_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    zero_mul, sub_zero, add_zero] at h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A product state $\alpha \otimes \beta$ cannot violate the CHSH inequality: its maximal CHSH
value equals `2`. -/
@[category test, AMS 15 81]
theorem chshValue_kronecker {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {α : Matrix A A ℂ} {β : Matrix B B ℂ}
    (hα : IsDensityMatrix α) (hβ : IsDensityMatrix β) :
    chshValue (α ⊗ₖ β) = 2 := by
  have hρ : IsDensityMatrix (α ⊗ₖ β) := ⟨hα.1.kronecker hβ.1, by
    rw [Matrix.trace_kronecker, hα.2, hβ.2, mul_one]⟩
  refine le_antisymm ?_ (two_le_chshValue hρ)
  refine csSup_le ?_ ?_
  · exact ⟨((α ⊗ₖ β) * chshOperator 1 1 1 1).trace.re, 1, 1, 1, 1,
      isDichotomicObservable_one, isDichotomicObservable_one,
      isDichotomicObservable_one, isDichotomicObservable_one, rfl⟩
  · rintro r ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, rfl⟩
    have ha₀ := expectation_dichotomic_mem_Icc hα hA₀
    have ha₁ := expectation_dichotomic_mem_Icc hα hA₁
    have hb₀ := expectation_dichotomic_mem_Icc hβ hB₀
    have hb₁ := expectation_dichotomic_mem_Icc hβ hB₁
    have htr : ((α ⊗ₖ β) * chshOperator A₀ A₁ B₀ B₁).trace.re =
        (α * A₀).trace.re * (β * B₀).trace.re +
        (α * A₀).trace.re * (β * B₁).trace.re +
        (α * A₁).trace.re * (β * B₀).trace.re -
        (α * A₁).trace.re * (β * B₁).trace.re := by
      simp only [chshOperator, mul_sub, mul_add, ← Matrix.mul_kronecker_mul, Matrix.trace_sub,
        Matrix.trace_add, Matrix.trace_kronecker, Complex.sub_re, Complex.add_re, Complex.mul_re,
        ha₀.2.2, ha₁.2.2, hb₀.2.2, hb₁.2.2, mul_zero, sub_zero]
    rw [htr]
    set a₀ := (α * A₀).trace.re
    set a₁ := (α * A₁).trace.re
    set b₀ := (β * B₀).trace.re
    set b₁ := (β * B₁).trace.re
    have hab : ∀ {a x : ℝ}, -1 ≤ a → a ≤ 1 → a * x ≤ |x| := fun {a x} hlo hhi =>
      calc a * x ≤ |a * x| := le_abs_self _
        _ = |a| * |x| := abs_mul _ _
        _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hlo, hhi⟩) (abs_nonneg _)
        _ = |x| := one_mul _
    have h1 := hab (x := b₀ + b₁) ha₀.1 ha₀.2.1
    have h2 := hab (x := b₀ - b₁) ha₁.1 ha₁.2.1
    have hpm : |b₀ + b₁| + |b₀ - b₁| ≤ 2 := by
      rcases le_or_gt 0 (b₀ + b₁) with h | h <;> rcases le_or_gt 0 (b₀ - b₁) with h' | h'
      · rw [abs_of_nonneg h, abs_of_nonneg h']; linarith [hb₀.2.1]
      · rw [abs_of_nonneg h, abs_of_neg h']; linarith [hb₁.2.1]
      · rw [abs_of_neg h, abs_of_nonneg h']; linarith [hb₁.1]
      · rw [abs_of_neg h, abs_of_neg h']; linarith [hb₀.1]
    linarith

/-! ### Open Quantum Problem 21 and variants -/

/--
**Open Quantum Problem 21: Bell violation by tensoring.** Can one find bipartite density
operators $\rho_1, \rho_2$, neither of which violates any CHSH Bell inequality, such that
$\rho_1 \otimes \rho_2$ violates the CHSH inequality?

Solved affirmatively by Navascués and Vértesi [NV11]: there exist finite-dimensional bipartite
density matrices $\rho_1, \rho_2$ (in fact, two-qubit states; see
`bell_violation_by_tensoring.variants.two_qubit`) with $\beta_{\mathrm{CHSH}}(\rho_1) \le 2$ and
$\beta_{\mathrm{CHSH}}(\rho_2) \le 2$, yet $\beta_{\mathrm{CHSH}}(\rho_1 \otimes \rho_2) > 2$.
-/
@[category research solved, question, AMS 15 47 81]
theorem bell_violation_by_tensoring :
    ∃ (dA₁ dB₁ dA₂ dB₂ : ℕ)
      (ρ₁ : Matrix (Fin dA₁ × Fin dB₁) (Fin dA₁ × Fin dB₁) ℂ)
      (ρ₂ : Matrix (Fin dA₂ × Fin dB₂) (Fin dA₂ × Fin dB₂) ℂ),
      IsDensityMatrix ρ₁ ∧ IsDensityMatrix ρ₂ ∧
      chshValue ρ₁ ≤ 2 ∧ chshValue ρ₂ ≤ 2 ∧
      2 < chshValue (bipartiteTensor ρ₁ ρ₂) := by
  sorry

/--
Navascués and Vértesi [NV11] established CHSH activation already for two-qubit states: there exist
$\rho_1, \rho_2$ on $\mathbb{C}^2 \otimes \mathbb{C}^2$ with $\beta_{\mathrm{CHSH}}(\rho_1) \le 2$
and $\beta_{\mathrm{CHSH}}(\rho_2) \le 2$ (in fact, each admits a $2$-symmetric extension on an
opposite subsystem, so arbitrarily many copies of either alone remain CHSH-local) such that
$\beta_{\mathrm{CHSH}}(\rho_1 \otimes \rho_2) > 2$ (reaching at least $2.023$).
-/
@[category research solved, AMS 15 47 81]
theorem bell_violation_by_tensoring.variants.two_qubit :
    ∃ (ρ₁ ρ₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      IsDensityMatrix ρ₁ ∧ IsDensityMatrix ρ₂ ∧
      chshValue ρ₁ ≤ 2 ∧ chshValue ρ₂ ≤ 2 ∧
      2 < chshValue (bipartiteTensor ρ₁ ρ₂) := by
  sorry

/--
Navascués and Vértesi [NV11] also showed self-activation of CHSH nonlocality from two identical
copies of a single CHSH-local state: there exist finite dimensions $d_A, d_B$ (specifically
$d_A = d_B = 4$ suffices, built from a two-qubit activating pair with a classical flag) and a
density matrix $\rho$ on $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ with
$\beta_{\mathrm{CHSH}}(\rho) \le 2$ and $\beta_{\mathrm{CHSH}}(\rho \otimes \rho) > 2$.
-/
@[category research solved, AMS 15 47 81]
theorem bell_violation_by_tensoring.variants.identical_copies :
    ∃ (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      IsDensityMatrix ρ ∧ chshValue ρ ≤ 2 ∧
      2 < chshValue (bipartiteTensor ρ ρ) := by
  sorry

end OpenQuantumProblem21
