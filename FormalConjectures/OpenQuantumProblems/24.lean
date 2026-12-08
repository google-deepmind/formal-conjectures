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
# Open Quantum Problem 24: Secret key from all entangled states

## Mathematical problem

Can all bipartite entangled states be used to generate secret keys? That is, is the
*distillable key* $K_D(\rho_{AB})$ positive for every entangled finite-dimensional bipartite state
$\rho_{AB}$?

The distillable key is the optimal asymptotic rate of secret bits that Alice and Bob can
extract from many copies of $\rho_{AB}$ by local operations and public communication (LOPC),
when the eavesdropper holds a purification of $\rho_{AB}$. By the theorem of Horodecki,
Horodecki, Horodecki and Oppenheim (2005, 2009), $K_D(\rho_{AB})$ equals the optimal rate at
which *private states* can be distilled from $\rho_{AB}$ by local operations and classical
communication (LOCC). A private state with key dimension $D$ is
$$\gamma = \frac{1}{D} \sum_{i,j=0}^{D-1} |i i\rangle\langle j j|_{AB} \otimes
U_i \, \sigma_{A'B'} \, U_j^\dagger$$
for a state $\sigma_{A'B'}$ of the *shield* systems and unitaries $U_i$ on $A'B'$; measuring the
key systems $AB$ of $\gamma$ yields $\log_2 D$ perfect secret bits.

## Status

- Separable states have zero distillable key (Curty–Lewenstein–Lütkenhaus 2004).
- Positive distillable entanglement implies positive distillable key, but the converse fails:
  Horodecki, Horodecki, Horodecki and Oppenheim (2005) found bound entangled (even PPT) states
  with positive key, and Horodecki et al. (2008) found such states already in dimension
  $4 \otimes 4$.
- Whether *every* entangled state has positive distillable key is open; in particular it is open
  whether every PPT entangled state has positive key.

## Formalization notes

- Following the Horodecki–Horodecki–Horodecki–Oppenheim theorem, the key is defined through LOCC
  distillation of private states; the eavesdropper is implicit.
- An LOCC channel is a finite composition of *one-way rounds*: one party applies a quantum
  instrument with Kraus operators $A_{ij}$ (outcome $i$), announces $i$, and the other party
  applies a channel with Kraus operators $B_{ik}$. Parties may keep copies of announced outcomes
  in their (arbitrary-dimensional) output registers, so finite compositions of one-way rounds give
  all finite-round LOCC channels.
- Closeness to a private state uses the trace distance in its variational form:
  $\frac12 \|\rho - \gamma\|_1 = \max_{0 \le P \le I} \operatorname{Tr}[P(\rho - \gamma)]$ for
  states $\rho, \gamma$.
- A rate $R > 0$ is achievable if for every $\varepsilon > 0$ and all large $n$, $n$ copies of
  $\rho$ can be transformed by LOCC into a state $\varepsilon$-close to a private state with at
  least $Rn$ key bits; $K_D(\rho) > 0$ iff some rate $R > 0$ is achievable.
- Tensor powers are reindexed from `(Fin n → Fin a)` to `Fin (a ^ n)` with
  `finFunctionFinEquiv`.

*References:*
- Open Quantum Problems, Problem 24:
  <https://oqp.iqoqi.oeaw.ac.at/secret-key-from-all-entangled-states>
- Formal Conjectures issue #3440:
  <https://github.com/google-deepmind/formal-conjectures/issues/3440>
- O. Krüger and R. F. Werner, *Some open problems in quantum information theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166) (2005).
- M. Curty, M. Lewenstein and N. Lütkenhaus, *Entanglement as a precondition for secure quantum
  key distribution*, Phys. Rev. Lett. 92, 217903 (2004),
  [arXiv:quant-ph/0307151](https://arxiv.org/abs/quant-ph/0307151).
- K. Horodecki, M. Horodecki, P. Horodecki and J. Oppenheim, *Secure key from bound
  entanglement*, Phys. Rev. Lett. 94, 160502 (2005),
  [arXiv:quant-ph/0309110](https://arxiv.org/abs/quant-ph/0309110).
- K. Horodecki, M. Horodecki, P. Horodecki and J. Oppenheim, *General paradigm for distilling
  classical key from quantum states*, IEEE Trans. Inf. Theory 55, 1898–1929 (2009),
  [arXiv:quant-ph/0506189](https://arxiv.org/abs/quant-ph/0506189).
- I. Devetak and A. Winter, *Distillation of secret key and entanglement from quantum states*,
  Proc. R. Soc. A 461, 207–235 (2005),
  [arXiv:quant-ph/0306078](https://arxiv.org/abs/quant-ph/0306078).
- K. Horodecki, Ł. Pankowski, M. Horodecki and P. Horodecki, *Low-dimensional bound entanglement
  with one-way distillable cryptographic key*, IEEE Trans. Inf. Theory 54, 2621–2625 (2008),
  [arXiv:quant-ph/0506203](https://arxiv.org/abs/quant-ph/0506203).
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder Kronecker

namespace OpenQuantumProblem24

/-- Operators on the bipartite space $\mathbb{C}^a \otimes \mathbb{C}^b$. -/
abbrev BOp (a b : ℕ) : Type := Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ

/-- A density matrix: positive semidefinite with unit trace. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A bipartite state is separable if it is a finite convex combination of product states. -/
def IsSeparable {a b : ℕ} (ρ : BOp a b) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (α : Fin n → Matrix (Fin a) (Fin a) ℂ)
    (β : Fin n → Matrix (Fin b) (Fin b) ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityMatrix (α i)) ∧
    (∀ i, IsDensityMatrix (β i)) ∧ ρ = ∑ i, (p i : ℂ) • (α i ⊗ₖ β i)

/-- The partial transpose on Bob's factor. -/
def partialTransposeB {a b : ℕ} (ρ : BOp a b) : BOp a b :=
  fun x y => ρ (x.1, y.2) (y.1, x.2)

/-- A bipartite operator has positive partial transpose (PPT). -/
def IsPPT {a b : ℕ} (ρ : BOp a b) : Prop :=
  (partialTransposeB ρ).PosSemidef

/-- LOCC channels, generated by one-way rounds in either direction and composition. -/
inductive IsLOCC : {a b a' b' : ℕ} → (BOp a b → BOp a' b') → Prop
  /-- Alice applies an instrument with Kraus operators `A i j` (outcome `i`), Bob applies a
  channel with Kraus operators `B i k` depending on `i`. -/
  | oneWayAB {a b a' b' r s t : ℕ} (A : Fin r → Fin s → Matrix (Fin a') (Fin a) ℂ)
      (B : Fin r → Fin t → Matrix (Fin b') (Fin b) ℂ)
      (hA : ∑ i, ∑ j, (A i j)ᴴ * A i j = 1) (hB : ∀ i, ∑ k, (B i k)ᴴ * B i k = 1) :
      IsLOCC (a := a) (b := b) (a' := a') (b' := b') fun X =>
        ∑ i, ∑ j, ∑ k, (A i j ⊗ₖ B i k) * X * (A i j ⊗ₖ B i k)ᴴ
  /-- Bob applies an instrument with Kraus operators `B i j` (outcome `i`), Alice applies a
  channel with Kraus operators `A i k` depending on `i`. -/
  | oneWayBA {a b a' b' r s t : ℕ} (B : Fin r → Fin s → Matrix (Fin b') (Fin b) ℂ)
      (A : Fin r → Fin t → Matrix (Fin a') (Fin a) ℂ)
      (hB : ∑ i, ∑ j, (B i j)ᴴ * B i j = 1) (hA : ∀ i, ∑ k, (A i k)ᴴ * A i k = 1) :
      IsLOCC (a := a) (b := b) (a' := a') (b' := b') fun X =>
        ∑ i, ∑ j, ∑ k, (A i k ⊗ₖ B i j) * X * (A i k ⊗ₖ B i j)ᴴ
  /-- The composition of two LOCC channels is LOCC. -/
  | comp {a b a' b' a'' b'' : ℕ} {Φ : BOp a b → BOp a' b'} {Ψ : BOp a' b' → BOp a'' b''} :
      IsLOCC Φ → IsLOCC Ψ → IsLOCC (Ψ ∘ Φ)

/-- The `n`-fold tensor power of a bipartite operator, grouped as
$(A_1 \cdots A_n) : (B_1 \cdots B_n)$ and reindexed to `Fin (a ^ n) × Fin (b ^ n)`. -/
noncomputable def tensorPower {a b : ℕ} (n : ℕ) (ρ : BOp a b) : BOp (a ^ n) (b ^ n) :=
  reindex (finFunctionFinEquiv.prodCongr finFunctionFinEquiv)
    (finFunctionFinEquiv.prodCongr finFunctionFinEquiv)
    (fun x y => ∏ t : Fin n, ρ (x.1 t, x.2 t) (y.1 t, y.2 t))

/-- The private state $\frac1D \sum_{i,j} |ii\rangle\langle jj| \otimes U_i \sigma U_j^\dagger$,
indexed by (key, shield) on each side. -/
noncomputable def privateStateAux (D sA sB : ℕ)
    (U : Fin D → Matrix (Fin sA × Fin sB) (Fin sA × Fin sB) ℂ)
    (σ : Matrix (Fin sA × Fin sB) (Fin sA × Fin sB) ℂ) :
    Matrix ((Fin D × Fin sA) × (Fin D × Fin sB)) ((Fin D × Fin sA) × (Fin D × Fin sB)) ℂ :=
  fun x y => if x.1.1 = x.2.1 ∧ y.1.1 = y.2.1 then
    (D : ℂ)⁻¹ * (U x.1.1 * σ * (U y.1.1)ᴴ) (x.1.2, x.2.2) (y.1.2, y.2.2) else 0

/-- `γ` is a private state with key dimension `D` and shield dimensions `sA`, `sB`. -/
def IsPrivateState {D sA sB : ℕ} (γ : BOp (D * sA) (D * sB)) : Prop :=
  ∃ (U : Fin D → Matrix (Fin sA × Fin sB) (Fin sA × Fin sB) ℂ)
    (σ : Matrix (Fin sA × Fin sB) (Fin sA × Fin sB) ℂ),
    IsDensityMatrix σ ∧ (∀ i, U i ∈ unitaryGroup (Fin sA × Fin sB) ℂ) ∧
    γ = reindex (finProdFinEquiv.prodCongr finProdFinEquiv)
      (finProdFinEquiv.prodCongr finProdFinEquiv) (privateStateAux D sA sB U σ)

/-- Variational trace-distance bound: $\operatorname{Re} \operatorname{Tr}[P(\rho - \sigma)] \le
\varepsilon$ for every effect $0 \le P \le I$. For states this says
$\frac12 \|\rho - \sigma\|_1 \le \varepsilon$. -/
def IsTraceClose {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) (ε : ℝ) : Prop :=
  ∀ P : Matrix ι ι ℂ, P.PosSemidef → (1 - P).PosSemidef → (P * (ρ - σ)).trace.re ≤ ε

/-- `ρ` has positive distillable key: some rate `R > 0` of private-state distillation by LOCC is
achievable. -/
def HasPositiveKey {a b : ℕ} (ρ : BOp a b) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (k sA sB : ℕ) (Λ : BOp (a ^ n) (b ^ n) → BOp (2 ^ k * sA) (2 ^ k * sB))
      (γ : BOp (2 ^ k * sA) (2 ^ k * sB)),
      R * n ≤ k ∧ IsLOCC Λ ∧ IsPrivateState γ ∧ IsTraceClose (Λ (tensorPower n ρ)) γ ε

/-! ### Basic API -/

/-- Product states are separable. -/
@[category API, AMS 81]
theorem isSeparable_kronecker {a b : ℕ} {α : Matrix (Fin a) (Fin a) ℂ}
    {β : Matrix (Fin b) (Fin b) ℂ} (hα : IsDensityMatrix α) (hβ : IsDensityMatrix β) :
    IsSeparable (α ⊗ₖ β) := by
  refine ⟨1, fun _ => 1, fun _ => α, fun _ => β, fun _ => zero_le_one, ?_, fun _ => hα,
    fun _ => hβ, ?_⟩
  · rw [Fin.sum_univ_one]
  · rw [Fin.sum_univ_one, Complex.ofReal_one, one_smul]

/-- The partial transpose of a product operator. -/
@[category API, AMS 81]
theorem partialTransposeB_kronecker {a b : ℕ} (α : Matrix (Fin a) (Fin a) ℂ)
    (β : Matrix (Fin b) (Fin b) ℂ) : partialTransposeB (α ⊗ₖ β) = α ⊗ₖ βᵀ := by
  ext x y
  rw [partialTransposeB, kronecker_apply, kronecker_apply, transpose_apply]

/-- **Peres' criterion.** Separable states are PPT. -/
@[category API, AMS 81]
theorem IsSeparable.isPPT {a b : ℕ} {ρ : BOp a b} (h : IsSeparable ρ) : IsPPT ρ := by
  obtain ⟨n, p, α, β, hp, -, hα, hβ, rfl⟩ := h
  have hlin : partialTransposeB (∑ i, (p i : ℂ) • (α i ⊗ₖ β i)) =
      ∑ i, (p i : ℂ) • partialTransposeB (α i ⊗ₖ β i) := by
    ext x y
    simp only [partialTransposeB, Matrix.sum_apply, Matrix.smul_apply]
  rw [IsPPT, hlin]
  refine posSemidef_sum _ fun i _ => ?_
  rw [partialTransposeB_kronecker]
  exact ((hα i).1.kronecker (hβ i).1.transpose).smul (Complex.zero_le_real.mpr (hp i))

/-- LOCC channels are closed under composition. -/
@[category API, AMS 81]
theorem IsLOCC.comp' {a b a' b' a'' b'' : ℕ} {Φ : BOp a b → BOp a' b'}
    {Ψ : BOp a' b' → BOp a'' b''} (hΦ : IsLOCC Φ) (hΨ : IsLOCC Ψ) :
    IsLOCC fun X => Ψ (Φ X) :=
  IsLOCC.comp hΦ hΨ

/-! ### Sanity checks -/

/-- The identity channel is LOCC. -/
@[category test, AMS 81]
theorem isLOCC_id {a b : ℕ} : IsLOCC (fun X : BOp a b => X) := by
  have h := IsLOCC.oneWayAB (a := a) (b := b) (a' := a) (b' := b) (r := 1) (s := 1) (t := 1)
    (fun _ _ => 1) (fun _ _ => 1)
    (by rw [Fin.sum_univ_one, Fin.sum_univ_one, conjTranspose_one, one_mul])
    (fun _ => by rw [Fin.sum_univ_one, conjTranspose_one, one_mul])
  have hfun : (fun X : BOp a b => ∑ i : Fin 1, ∑ j : Fin 1, ∑ k : Fin 1,
      ((fun _ _ => (1 : Matrix (Fin a) (Fin a) ℂ)) i j ⊗ₖ
        (fun _ _ => (1 : Matrix (Fin b) (Fin b) ℂ)) i k) * X *
      ((fun _ _ => (1 : Matrix (Fin a) (Fin a) ℂ)) i j ⊗ₖ
        (fun _ _ => (1 : Matrix (Fin b) (Fin b) ℂ)) i k)ᴴ) = fun X => X := by
    funext X
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, one_kronecker_one,
      conjTranspose_one, one_mul, mul_one]
  rw [hfun] at h
  exact h

/-- Every operator is `ε`-close to itself for `ε ≥ 0`. -/
@[category test, AMS 81]
theorem isTraceClose_self {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) : IsTraceClose ρ ρ ε := by
  intro P _ _
  rw [sub_self, mul_zero, trace_zero, Complex.zero_re]
  exact hε

/-- The maximally mixed two-qubit state $I/4 = (I/2) \otimes (I/2)$ is separable. -/
@[category test, AMS 81]
theorem isSeparable_maximallyMixed :
    IsSeparable (((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
      ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  have hd : IsDensityMatrix ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    refine ⟨PosSemidef.one.smul (by rw [hhalf]; exact Complex.zero_le_real.mpr (by norm_num1)),
      ?_⟩
    rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num1
  exact isSeparable_kronecker hd hd

/-! ### Main statements -/

/-- **Separable states have no key** (Curty–Lewenstein–Lütkenhaus 2004). -/
@[category research solved, AMS 81 94]
theorem not_hasPositiveKey_of_isSeparable {a b : ℕ} (ρ : BOp a b) (hρ : IsDensityMatrix ρ)
    (hsep : IsSeparable ρ) : ¬ HasPositiveKey ρ := by
  sorry

/-- **Key from bound entanglement** (Horodecki–Horodecki–Horodecki–Oppenheim 2005; in dimension
$4 \otimes 4$, Horodecki–Pankowski–Horodecki–Horodecki 2008). There is an entangled PPT state with
positive distillable key. -/
@[category research solved, AMS 81 94]
theorem exists_ppt_entangled_hasPositiveKey :
    ∃ ρ : BOp 4 4, IsDensityMatrix ρ ∧ IsPPT ρ ∧ ¬ IsSeparable ρ ∧ HasPositiveKey ρ := by
  sorry

/-- **Open Quantum Problem 24.** Does every entangled bipartite state have positive distillable
key? -/
@[category research open, question, AMS 81 94]
theorem oqp24 {a b : ℕ} (ρ : BOp a b) (hρ : IsDensityMatrix ρ) (hent : ¬ IsSeparable ρ) :
    HasPositiveKey ρ := by
  sorry

/-- **Open Quantum Problem 24, PPT case.** Does every entangled PPT state have positive
distillable key? -/
@[category research open, question, AMS 81 94]
theorem oqp24.variants.ppt {a b : ℕ} (ρ : BOp a b) (hρ : IsDensityMatrix ρ) (hppt : IsPPT ρ)
    (hent : ¬ IsSeparable ρ) : HasPositiveKey ρ := by
  sorry

end OpenQuantumProblem24
