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
public import QuantumInfo.Entropy.VonNeumann

/-!
# Repeated measurements of a quantum system

A finite-outcome measurement step is given by a complete family of Kraus operators.
Products of these operators give the joint record probabilities and the unnormalized
conditional states on a purifying reference system.

* X. Cao, [Planckian bound on quantum dynamical entropy](https://arxiv.org/abs/2507.20914v5),
  equations (3) and (5)–(10).
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators

noncomputable section

namespace Monitoring

variable {D X : Type*} [Fintype D] [DecidableEq D] [Fintype X]

/-- One measurement step with one Kraus operator per outcome, including any preceding
unitary evolution. -/
structure Step (D X : Type*) [Fintype D] [DecidableEq D] [Fintype X] where
  op : X → Matrix D D ℂ
  complete : ∑ m, (op m)ᴴ * op m = 1

/-- The chronological product of step operators, with the latest operator on the left. -/
def Step.recordOperator (K : Step D X) : (n : ℕ) → (Fin n → X) → Matrix D D ℂ
  | 0, _ => 1
  | n + 1, r => K.recordOperator n (fun i ↦ r i.succ) * K.op (r 0)

/-- Summing the squared record operators over complete records gives the identity. -/
@[category API, AMS 81 94]
theorem Step.recordOperator_complete (K : Step D X) (n : ℕ) :
    ∑ r : Fin n → X, (K.recordOperator n r)ᴴ * K.recordOperator n r = 1 := by
  induction n with
  | zero => simp [recordOperator]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ X)).sum_comp
      (fun r ↦ (K.recordOperator (n + 1) r)ᴴ * K.recordOperator (n + 1) r)]
    simp only [Fin.consEquiv_apply, recordOperator, Fin.cons_zero, Fin.cons_succ,
      Matrix.conjTranspose_mul]
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ m : X, (K.op m)ᴴ *
          (∑ r : Fin n → X, (K.recordOperator n r)ᴴ * K.recordOperator n r) *
          K.op m := by
        simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = 1 := by simpa [ih] using K.complete

/-- The unnormalized state of the purifying reference system conditioned on a complete
measurement record, in the matrix convention of Cao's equation (5). -/
def Step.recordState (K : Step D X) (ρ : MState D) {n : ℕ} (r : Fin n → X) :
    HermitianMat D ℂ :=
  (1 : HermitianMat D ℂ).conj ((K.recordOperator n r * (ρ.M ^ (1 / 2 : ℝ)).mat)ᴴ)

/-- Every unnormalized conditional reference state is positive semidefinite. -/
@[category API, AMS 81 94]
theorem Step.recordState_nonneg (K : Step D X) (ρ : MState D) {n : ℕ}
    (r : Fin n → X) : 0 ≤ K.recordState ρ r :=
  HermitianMat.conj_nonneg _ zero_le_one

/-- Averaging the unnormalized reference states over all outcomes recovers the initial
density operator. -/
@[category API, AMS 81 94]
theorem Step.sum_recordState (K : Step D X) (ρ : MState D) (n : ℕ) :
    ∑ r : Fin n → X, K.recordState ρ r = ρ.M := by
  let R := ρ.M ^ (1 / 2 : ℝ)
  apply HermitianMat.ext
  simp only [HermitianMat.mat_finset_sum, recordState, HermitianMat.conj_apply_mat,
    HermitianMat.mat_one, Matrix.mul_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  change ∑ r : Fin n → X, R.matᴴ * (K.recordOperator n r)ᴴ *
    (K.recordOperator n r * R.mat) = ρ.M.mat
  rw [R.H.eq]
  calc
    _ = R.mat * (∑ r : Fin n → X, (K.recordOperator n r)ᴴ *
        K.recordOperator n r) * R.mat := by
      simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = ρ.M.mat := by
      rw [K.recordOperator_complete, Matrix.mul_one]
      exact HermitianMat.pow_half_mul ρ.nonneg

/-- The probability of a complete record. -/
def Step.recordProb (K : Step D X) (ρ : MState D) {n : ℕ} (r : Fin n → X) : ℝ :=
  (K.recordState ρ r).trace

/-- The record probabilities are nonnegative. -/
@[category API, AMS 81 94]
theorem Step.recordProb_nonneg (K : Step D X) (ρ : MState D) {n : ℕ} (r : Fin n → X) :
    0 ≤ K.recordProb ρ r :=
  HermitianMat.trace_nonneg (K.recordState_nonneg ρ r)

/-- The probabilities of all possible records add up to one. -/
@[category API, AMS 81 94]
theorem Step.sum_recordProb (K : Step D X) (ρ : MState D) (n : ℕ) :
    ∑ r : Fin n → X, K.recordProb ρ r = 1 := by
  simp only [recordProb, ← HermitianMat.trace_sum, sum_recordState, MState.tr]

/-- The unnormalized reference state conditioned only on the outcome at time `j`. -/
def Step.marginalState [DecidableEq X] (K : Step D X) (ρ : MState D) {n : ℕ}
    (j : Fin n) (m : X) : HermitianMat D ℂ :=
  ∑ r : Fin n → X, if r j = m then K.recordState ρ r else 0

/-- Each marginal reference state is positive semidefinite. -/
@[category API, AMS 81 94]
theorem Step.marginalState_nonneg [DecidableEq X] (K : Step D X) (ρ : MState D)
    {n : ℕ} (j : Fin n) (m : X) : 0 ≤ K.marginalState ρ j m := by
  apply Finset.sum_nonneg
  intro r hr
  split_ifs
  · exact K.recordState_nonneg ρ r
  · exact le_rfl

/-- The marginal reference states also average to the initial state. -/
@[category API, AMS 81 94]
theorem Step.sum_marginalState [DecidableEq X] (K : Step D X) (ρ : MState D)
    {n : ℕ} (j : Fin n) : ∑ m : X, K.marginalState ρ j m = ρ.M := by
  unfold marginalState
  rw [Finset.sum_comm]
  simpa using K.sum_recordState ρ n

/-- The trace of the scalar entropy function on a possibly unnormalized Hermitian matrix.
For a positive semidefinite matrix $B$ of trace $p>0$, it equals
$-p\log p + p S(B/p)$, and it vanishes for the zero matrix. -/
def matrixEntropy (B : HermitianMat D ℂ) : ℝ :=
  (B.cfc Real.negMulLog).trace

/-- The trace formula agrees with Physlib's von Neumann entropy on a normalized state. -/
@[category API, AMS 81 94]
theorem matrixEntropy_mstate (ρ : MState D) : matrixEntropy ρ.M = Sᵥₙ ρ :=
  (Sᵥₙ_eq_trace_cfc_negMulLog ρ).symm

/-- Scaling a density matrix gives the unnormalized entropy used in the entropy defect. -/
@[category API, AMS 81 94]
theorem matrixEntropy_smul_mstate (ρ : MState D) (p : ℝ) :
    matrixEntropy (p • ρ.M) = Real.negMulLog p + p * Sᵥₙ ρ := by
  rw [matrixEntropy, ← HermitianMat.cfc_const_mul_id, ← HermitianMat.cfc_comp_apply]
  have h : (fun x ↦ Real.negMulLog (p * x)) =
      (fun x ↦ Real.negMulLog p * x + p * Real.negMulLog x) := by
    funext x
    rw [Real.negMulLog_mul, mul_comm x]
  rw [h, HermitianMat.cfc_add_apply, HermitianMat.cfc_const_mul_id,
    HermitianMat.cfc_const_mul, HermitianMat.trace_add, HermitianMat.trace_smul,
    HermitianMat.trace_smul, MState.tr, mul_one, Sᵥₙ_eq_trace_cfc_negMulLog]

/-- Cao's simplified CNT dynamical entropy for a finite record (equation (3)).
Writing $B^j_m$ for the unnormalized marginal reference state, its entropy defect is
$\sum_m -\mathrm{Tr}(B^j_m\log B^j_m)-S(\rho)$ at time $j$.
Using these unnormalized states also covers zero-probability outcomes. -/
def Step.cntEntropy [DecidableEq X] (K : Step D X) (ρ : MState D) (n : ℕ) : ℝ :=
  (∑ r : Fin n → X, Real.negMulLog (K.recordProb ρ r)) +
    n * Sᵥₙ ρ - ∑ j : Fin n, ∑ m : X, matrixEntropy (K.marginalState ρ j m)

/-- An empty observation record has zero CNT entropy. -/
@[category API, AMS 81 94]
theorem Step.cntEntropy_zero [DecidableEq X] (K : Step D X) (ρ : MState D) :
    K.cntEntropy ρ 0 = 0 := by
  have h := K.sum_recordProb ρ 0
  rw [Fintype.sum_unique] at h
  simp [cntEntropy, h]

/-- Measuring a single possible outcome under a complete Kraus family reveals no
information about the reference system. -/
@[category API, AMS 81 94]
theorem Step.cntEntropy_of_unique [DecidableEq X] [Unique X] (K : Step D X)
    (ρ : MState D) (n : ℕ) : K.cntEntropy ρ n = 0 := by
  have h := K.sum_recordState ρ n
  have hp := K.sum_recordProb ρ n
  simp only [Fintype.sum_unique] at h hp
  change K.recordState ρ (fun _ : Fin n ↦ default) = ρ.M at h
  change K.recordProb ρ (fun _ : Fin n ↦ default) = 1 at hp
  simp [cntEntropy, marginalState, h, hp, matrixEntropy_mstate]

/-- Gibbs density operator $e^{-\beta H}/\mathrm{Tr}(e^{-\beta H})$. -/
def gibbsDensity [Nonempty D] (H : HermitianMat D ℂ) (β : ℝ) : MState D :=
  let B := ((-β) • H).exp
  have hB : 0 < B := HermitianMat.exp_pos _
  { M := B.trace⁻¹ • B
    nonneg := smul_nonneg (inv_nonneg.mpr (HermitianMat.trace_nonneg hB.le)) hB.le
    tr := by rw [HermitianMat.trace_smul, inv_mul_cancel₀ (HermitianMat.trace_pos hB).ne'] }

open scoped Matrix.Norms.L2Operator in
/-- Schrödinger time evolution $e^{-i\delta H}$ in units with $\hbar=1$. -/
def evolution (H : HermitianMat D ℂ) (δ : ℝ) : unitary (Matrix D D ℂ) :=
  selfAdjoint.expUnitary
    ⟨((-δ) • H).mat, Matrix.isHermitian_iff_isSelfAdjoint.mp ((-δ) • H).H⟩

/-- The scalar two-outcome measurement function in Cao's setup, with outcomes $-1,+1$. -/
def binaryProfile (m : Bool) (x : ℝ) : ℝ :=
  (1 + (if m then 1 else -1) * x) / Real.sqrt (2 * (1 + x ^ 2))

/-- The two scalar Kraus amplitudes have squared sum equal to one. -/
@[category API, AMS 81 94]
theorem binaryProfile_sq_add (x : ℝ) :
    binaryProfile false x ^ 2 + binaryProfile true x ^ 2 = 1 := by
  have h : 0 < 2 * (1 + x ^ 2) := by positivity
  simp [binaryProfile, div_pow]
  field_simp
  rw [Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2)]
  ring

/-- The weak-time-step version of the binary Kraus operators, via spectral calculus. -/
def binaryKraus (Q : HermitianMat D ℂ) (δ : ℝ) (m : Bool) : HermitianMat D ℂ :=
  Q.cfc (fun x ↦ binaryProfile m (Real.sqrt δ * x))

/-- Monitoring the zero observable gives equal scalar Kraus amplitudes. -/
@[simp, category API, AMS 81 94]
theorem binaryKraus_zero (δ : ℝ) (m : Bool) :
    binaryKraus (0 : HermitianMat D ℂ) δ m = (Real.sqrt 2)⁻¹ • 1 := by
  simp [binaryKraus, binaryProfile, one_div]

/-- The binary measurement satisfies Kraus completeness. -/
@[category API, AMS 81 94]
theorem binaryKraus_complete (Q : HermitianMat D ℂ) (δ : ℝ) :
    ∑ m : Bool, (binaryKraus Q δ m).matᴴ * (binaryKraus Q δ m).mat = 1 := by
  rw [Fintype.sum_bool]
  rw [(binaryKraus Q δ false).H.eq, (binaryKraus Q δ true).H.eq]
  unfold binaryKraus
  rw [← HermitianMat.mat_cfc_mul_apply, ← HermitianMat.mat_cfc_mul_apply,
    ← HermitianMat.mat_add, ← HermitianMat.cfc_add_apply]
  have h : (fun x ↦ binaryProfile true (Real.sqrt δ * x) *
      binaryProfile true (Real.sqrt δ * x) +
      binaryProfile false (Real.sqrt δ * x) * binaryProfile false (Real.sqrt δ * x)) =
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    funext x
    simpa [pow_two, add_comm] using binaryProfile_sq_add (Real.sqrt δ * x)
  rw [h, HermitianMat.cfc_const, one_smul, HermitianMat.mat_one]

/-- One period of unitary time evolution followed by the binary measurement. -/
def binaryStep (H Q : HermitianMat D ℂ) (δ : ℝ) : Step D Bool where
  op m := (binaryKraus Q δ m).mat * (evolution H δ).val
  complete := by
    let U := (evolution H δ).val
    change ∑ m : Bool, ((binaryKraus Q δ m).mat * U)ᴴ *
      ((binaryKraus Q δ m).mat * U) = 1
    calc
      _ = Uᴴ * (∑ m : Bool, (binaryKraus Q δ m).matᴴ *
          (binaryKraus Q δ m).mat) * U := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add]
      _ = 1 := by
        rw [binaryKraus_complete, Matrix.mul_one]
        exact Unitary.star_mul_self_of_mem (evolution H δ).property

open Filter Topology in
/-- Existence of a rate for entropy `S L n δ`, with the thermodynamic limit in the
box size `L` first. The outer limit is joint: the observation time $n\delta$ tends
to infinity while the positive step size $\delta$ tends to zero. -/
def HasEntropyRate (S : ℕ → ℕ → ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ g : ℕ → ℝ → ℝ,
    (∀ (n : ℕ) (δ : ℝ), 0 < n → 0 < δ →
      Tendsto (fun L ↦ S L n δ / ((n : ℝ) * δ)) atTop (𝓝 (g n δ))) ∧
    ∀ ε > 0, ∃ T η : ℝ, 0 < T ∧ 0 < η ∧
      ∀ (n : ℕ) (δ : ℝ), 0 < δ → δ < η → T ≤ (n : ℝ) * δ →
        |g n δ - s| < ε

open Filter Topology in
/-- An exactly linear entropy function has its prescribed rate. -/
@[category API, AMS 81 94]
theorem hasEntropyRate_linear (s : ℝ) :
    HasEntropyRate (fun _ n δ ↦ s * ((n : ℝ) * δ)) s := by
  refine ⟨fun _ _ ↦ s, ?_, ?_⟩
  · intro n δ hn hδ
    have htime : (n : ℝ) * δ ≠ 0 := by positivity
    simp [mul_div_cancel_right₀ _ htime]
  · intro ε hε
    refine ⟨1, 1, one_pos, one_pos, ?_⟩
    intro n δ _ _ _
    simpa using hε

end Monitoring
