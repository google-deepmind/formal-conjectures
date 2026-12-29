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
# Open Quantum Problem 8: Qubit formula for relative entropy of entanglement

**Problem:** Find a closed formula for the relative entropy of entanglement of an arbitrary
two-qubit state $\rho$ on $\mathbb{C}^2 \otimes \mathbb{C}^2$.

The *relative entropy of entanglement* [VPRK97, VP98] of a bipartite density matrix $\rho$ is
$$E_R(\rho) = \inf_{\sigma \in \mathcal{D}} S(\rho \| \sigma),$$
where $\mathcal{D}$ is the convex set of separable states (or of states with a positive partial
transpose, PPT) and
$$S(\rho \| \sigma) = \operatorname{Tr}[\rho(\log \rho - \log \sigma)]$$
is the quantum relative entropy, with $S(\rho \| \sigma) = +\infty$ whenever
$\operatorname{supp} \rho \not\subseteq \operatorname{supp} \sigma$ (equivalently
$\ker \sigma \not\subseteq \ker \rho$). Operationally, $E_R$ quantifies the distinguishability of
$\rho$ from $\mathcal{D}$ in asymmetric quantum hypothesis testing (quantum Stein's lemma), and
provides an upper bound on distillable entanglement.

For two qubits, the Peres–Horodecki criterion [Pe96, HHH96] implies that the sets of separable
states and PPT states coincide, so both choices of $\mathcal{D}$ yield the same quantity. While
Hill and Wootters [HW97, Wo98] found a closed formula for the entanglement of formation of
arbitrary two-qubit states, no analogous closed-form expression is known for the relative entropy
of entanglement of general two-qubit states.

## Conventions

We use the natural logarithm `Real.log` (so entropies are measured in nats; the base-$2$
convention differs by a constant factor $1 / \ln 2$, e.g. $E_R(|\Phi^+\rangle\langle\Phi^+|) =
\ln 2$ here versus $1$ ebit in base $2$). When $\ker \sigma \subseteq \ker \rho$, the functional
calculus expressions `cfc Real.log ρ` and `cfc Real.log σ` agree with the support-restricted
operator logarithms inside $\operatorname{Tr}[\rho(\log \rho - \log \sigma)]$, because
`Real.log 0 = 0` matches $0 \log 0 = 0$ and every zero-eigenvalue eigenvector of $\sigma$ is
orthogonal to the support of $\rho$.

## Known results and partial progress

- **Faithfulness** [VPRK97, VP98]: $E_R(\rho) = 0$ if and only if $\rho$ is separable.
- **Pure states** [VP98]: for any bipartite pure state $\rho = |\psi\rangle\langle\psi|$,
  $E_R(\rho) = S(\operatorname{Tr}_B \rho)$, the von Neumann entropy of the reduced state.
- **Bell-diagonal and Werner states** [VPRK97, VP98]: for a two-qubit Bell-diagonal state with
  largest Bell eigenvalue $p_{\max}$, $E_R(\rho) = 0$ if $p_{\max} \le \frac{1}{2}$ and
  $E_R(\rho) = \ln 2 + p_{\max} \ln p_{\max} + (1 - p_{\max}) \ln (1 - p_{\max})$ if
  $p_{\max} > \frac{1}{2}$.
- **Inverse problem and uniqueness** [Is03, MI08, FG11]: given a boundary separable state
  $\sigma$, Ishizaka [Is03], Miranowicz and Ishizaka [MI08], and Friedland and Gour [FG11]
  characterized the states $\rho$ having $\sigma$ as a closest separable state. Full-rank states
  have a unique closest separable state [FG11], whereas rank-deficient states such as Bell states
  admit multiple closest separable states [MI08].

*References:*
- Open Quantum Problems, Problem 8:
  <https://oqp.iqoqi.oeaw.ac.at/qubit-formula-for-relative-entropy-of-entanglement>
- Formal Conjectures issue #3414:
  <https://github.com/google-deepmind/formal-conjectures/issues/3414>
- [KW05] O. Krüger and R. F. Werner, *Some Open Problems in Quantum Information Theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166) (2005), Problem 8.
- [Pe96] A. Peres, *Separability criterion for density matrices*,
  Phys. Rev. Lett. 77, 1413–1415 (1996),
  [arXiv:quant-ph/9604005](https://arxiv.org/abs/quant-ph/9604005).
- [HHH96] M. Horodecki, P. Horodecki and R. Horodecki,
  *Separability of mixed states: necessary and sufficient conditions*,
  Phys. Lett. A 223, 1–8 (1996),
  [arXiv:quant-ph/9605038](https://arxiv.org/abs/quant-ph/9605038).
- [VPRK97] V. Vedral, M. B. Plenio, M. A. Rippin and P. L. Knight,
  *Quantifying entanglement*, Phys. Rev. Lett. 78, 2275–2279 (1997),
  [arXiv:quant-ph/9702027](https://arxiv.org/abs/quant-ph/9702027).
- [VP98] V. Vedral and M. B. Plenio,
  *Entanglement measures and purification procedures*,
  Phys. Rev. A 57, 1619–1633 (1998),
  [arXiv:quant-ph/9707035](https://arxiv.org/abs/quant-ph/9707035).
- [HW97] S. Hill and W. K. Wootters, *Entanglement of a pair of quantum bits*,
  Phys. Rev. Lett. 78, 5022–5025 (1997),
  [arXiv:quant-ph/9703041](https://arxiv.org/abs/quant-ph/9703041).
- [Wo98] W. K. Wootters, *Entanglement of formation of an arbitrary state of two qubits*,
  Phys. Rev. Lett. 80, 2245–2248 (1998),
  [arXiv:quant-ph/9709029](https://arxiv.org/abs/quant-ph/9709029).
- [VW00] K. G. H. Vollbrecht and R. F. Werner, *Why two qubits are special*,
  J. Math. Phys. 41, 6772–6782 (2000),
  [arXiv:quant-ph/9910064](https://arxiv.org/abs/quant-ph/9910064).
- [Is03] S. Ishizaka, *Analytical formula determining the entanglement of states*,
  Phys. Rev. A 67, 060301(R) (2003),
  [arXiv:quant-ph/0210018](https://arxiv.org/abs/quant-ph/0210018).
- [MI08] A. Miranowicz and S. Ishizaka,
  *Closed formula for the relative entropy of entanglement*,
  Phys. Rev. A 78, 032310 (2008),
  [arXiv:0805.3134](https://arxiv.org/abs/0805.3134).
- [FG11] S. Friedland and G. Gour,
  *Closed formula for the relative entropy of entanglement in all dimensions*,
  J. Math. Phys. 52, 052201 (2011),
  [arXiv:1007.4544](https://arxiv.org/abs/1007.4544).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem8

/-! ## Core definitions -/

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose $\rho^\Gamma$ on the second factor, defined by
$(X \otimes Y)^\Gamma = X \otimes Y^\intercal$ on simple tensors and extended linearly. -/
def partialTranspose {n m : Type*} (ρ : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => ρ (i.1, j.2) (j.1, i.2)

/-- The partial trace $\operatorname{Tr}_B(\rho)$ over the second subsystem $m$. -/
def partialTraceB {n m : Type*} [Fintype m] (ρ : Matrix (n × m) (n × m) ℂ) : Matrix n n ℂ :=
  fun i j => ∑ k : m, ρ (i, k) (j, k)

/-- A bipartite matrix has a positive partial transpose (is PPT) if $\rho^\Gamma \succeq 0$. -/
def IsPPT {n m : Type*} [Fintype n] [Fintype m] (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef

/-- A state on $\mathbb{C}^n \otimes \mathbb{C}^m$ is separable if it is a finite convex
combination $\sum_i p_i\, \alpha_i \otimes \beta_i$ of products of density matrices. -/
def IsSeparable {n m : Type*} [Fintype n] [Fintype m] (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (α : Fin r → Matrix n n ℂ) (β : Fin r → Matrix m m ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityMatrix (α i)) ∧
      (∀ i, IsDensityMatrix (β i)) ∧ ρ = ∑ i, p i • (α i ⊗ₖ β i)

/-- The rank-one operator $|\psi\rangle\langle\psi|$ associated with a vector $\psi$. -/
def pureState {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- The maximally mixed state $\frac{1}{|\iota|} I$ on $\mathbb{C}^\iota$. -/
noncomputable def maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  ((Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ)

/-- The kernel inclusion $\ker \sigma \subseteq \ker \rho$, which for Hermitian matrices is
equivalent to $\operatorname{supp} \rho \subseteq \operatorname{supp} \sigma$. -/
def SupportContained {ι : Type*} [Fintype ι] (ρ σ : Matrix ι ι ℂ) : Prop :=
  ∀ v : ι → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0

/-- The von Neumann entropy $S(\rho) = -\operatorname{Tr}(\rho \log \rho)$ in nats
(with the convention $0 \log 0 = 0$). -/
noncomputable def vonNeumannEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) : ℝ :=
  -(ρ * cfc Real.log ρ).trace.re

/-- The finite trace formula $\operatorname{Re} \operatorname{Tr}[\rho(\log \rho - \log \sigma)]$
for the quantum relative entropy when $\ker \sigma \subseteq \ker \rho$. -/
noncomputable def quantumRelativeEntropyReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace.re

open scoped Classical in
/-- The quantum relative entropy $S(\rho \| \sigma) = \operatorname{Tr}[\rho(\log \rho - \log \sigma)]$
in nats, taking the value $+\infty$ (`⊤`) when $\ker \sigma \not\subseteq \ker \rho$. -/
noncomputable def quantumRelativeEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : EReal :=
  if SupportContained ρ σ then
    (quantumRelativeEntropyReal ρ σ : EReal)
  else
    ⊤

/-- The relative entropy of entanglement of a bipartite state $\rho$,
$E_R(\rho) = \inf_{\sigma \in \mathrm{Sep}} S(\rho \| \sigma)$ (in nats). -/
noncomputable def relativeEntropyOfEntanglement {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (ρ : Matrix (n × m) (n × m) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ σ : Matrix (n × m) (n × m) ℂ,
    IsSeparable σ ∧ quantumRelativeEntropy ρ σ = (x : EReal)}

/-- The PPT relative entropy of entanglement of a bipartite state $\rho$,
$E_R^{\mathrm{PPT}}(\rho) = \inf_{\sigma \in \mathrm{PPT}} S(\rho \| \sigma)$ (in nats). -/
noncomputable def relativeEntropyOfEntanglementPPT {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (ρ : Matrix (n × m) (n × m) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ σ : Matrix (n × m) (n × m) ℂ,
    IsDensityMatrix σ ∧ IsPPT σ ∧ quantumRelativeEntropy ρ σ = (x : EReal)}

/-! ## Explicit two-qubit families -/

/-- The four orthonormal two-qubit Bell state vectors:
- `bellVec 0` $= |\Phi^+\rangle = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$,
- `bellVec 1` $= |\Phi^-\rangle = \frac{1}{\sqrt{2}}(|00\rangle - |11\rangle)$,
- `bellVec 2` $= |\Psi^+\rangle = \frac{1}{\sqrt{2}}(|01\rangle + |10\rangle)$,
- `bellVec 3` $= |\Psi^-\rangle = \frac{1}{\sqrt{2}}(|01\rangle - |10\rangle)$. -/
noncomputable def bellVec : Fin 4 → (Fin 2 × Fin 2 → ℂ)
  | 0 => fun p => if p = (0, 0) ∨ p = (1, 1) then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0
  | 1 => fun p => if p = (0, 0) then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if p = (1, 1) then -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0
  | 2 => fun p => if p = (0, 1) ∨ p = (1, 0) then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0
  | 3 => fun p => if p = (0, 1) then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if p = (1, 0) then -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0

/-- A two-qubit Bell-diagonal state $\sum_{k=0}^3 p_k |\Phi_k\rangle\langle\Phi_k|$. -/
noncomputable def bellDiagonalState (p : Fin 4 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ k : Fin 4, p k • pureState (bellVec k)

/-- The two-qubit Werner state with singlet fidelity $F \in [0, 1]$,
$\rho_W(F) = F |\Psi^-\rangle\langle\Psi^-| + \frac{1 - F}{3}(I_4 - |\Psi^-\rangle\langle\Psi^-|)$. -/
noncomputable def wernerState (F : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  F • pureState (bellVec 3) + ((1 - F) / 3) • (1 - pureState (bellVec 3))

/-- The separable state $\frac{1}{2}|00\rangle\langle 00| + \frac{1}{2}|11\rangle\langle 11|$,
a closest separable state to the Bell state $|\Phi^+\rangle\langle\Phi^+|$. -/
noncomputable def bellClosestSep : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun p : Fin 2 × Fin 2 =>
    if p = (0, 0) ∨ p = (1, 1) then ((1 / 2 : ℝ) : ℂ) else 0

/-! ## Basic API -/

/-- A density matrix can only exist on a nonempty index type. -/
@[category API, AMS 15 81]
theorem IsDensityMatrix.nonempty {ι : Type*} [Fintype ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have htr : ρ.trace = 0 := by simp [Matrix.trace]
  rw [hρ.2] at htr
  exact one_ne_zero htr

/-- A separable state is a density matrix. -/
@[category API, AMS 15 81]
theorem IsSeparable.isDensityMatrix {n m : Type*} [Fintype n] [Fintype m]
    {ρ : Matrix (n × m) (n × m) ℂ} (h : IsSeparable ρ) : IsDensityMatrix ρ := by
  obtain ⟨r, p, α, β, hp, hsum, hα, hβ, rfl⟩ := h
  refine ⟨Matrix.posSemidef_sum _ fun i _ => ((hα i).1.kronecker (hβ i).1).smul (hp i), ?_⟩
  simp only [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker, (hα _).2, (hβ _).2,
    mul_one, Complex.real_smul]
  exact_mod_cast hsum

/-- Every separable state has a positive partial transpose. -/
@[category API, AMS 15 81]
theorem IsSeparable.isPPT {n m : Type*} [Fintype n] [Fintype m]
    {ρ : Matrix (n × m) (n × m) ℂ} (h : IsSeparable ρ) : IsPPT ρ := by
  obtain ⟨r, p, α, β, hp, -, hα, hβ, rfl⟩ := h
  have hpt : partialTranspose (∑ i, p i • (α i ⊗ₖ β i)) = ∑ i, p i • (α i ⊗ₖ (β i)ᵀ) := by
    ext x y
    simp [partialTranspose, Matrix.sum_apply]
  rw [IsPPT, hpt]
  exact Matrix.posSemidef_sum _ fun i _ => ((hα i).1.kronecker (hβ i).1.transpose).smul (hp i)

/-- The projector onto a coordinate basis vector is a density matrix. -/
@[category API, AMS 15 81]
theorem isDensityMatrix_single_diag_one {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι) :
    IsDensityMatrix (Matrix.single u u (1 : ℂ)) := by
  refine ⟨?_, Matrix.trace_single_eq_same _ _⟩
  rw [← Matrix.diagonal_single]
  exact Matrix.posSemidef_diagonal_iff.mpr fun j => by
    by_cases h : u = j <;> simp [h, eq_comm]

/-- On a nonempty finite index type, the maximally mixed state is a positive definite density
matrix. -/
@[category API, AMS 15 81]
theorem isDensityMatrix_maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsDensityMatrix (maximallyMixed ι) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨(Matrix.PosSemidef.one).smul (inv_nonneg.mpr hcard.le), ?_⟩
  simp [maximallyMixed, Matrix.trace_smul, Complex.real_smul]

/-- The maximally mixed state is positive definite on a nonempty index type. -/
@[category API, AMS 15 81]
theorem posDef_maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (maximallyMixed ι).PosDef := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact (Matrix.PosDef.one).smul (inv_pos.mpr hcard)

/-- The maximally mixed state on a nonempty bipartite space is separable. -/
@[category API, AMS 15 81]
theorem isSeparable_maximallyMixed (n m : Type*) [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] :
    IsSeparable (maximallyMixed (n × m)) := by
  have h1 : IsDensityMatrix (maximallyMixed n) := isDensityMatrix_maximallyMixed n
  have h2 : IsDensityMatrix (maximallyMixed m) := isDensityMatrix_maximallyMixed m
  refine ⟨1, fun _ => 1, fun _ => maximallyMixed n, fun _ => maximallyMixed m,
    fun _ => zero_le_one, by simp, fun _ => h1, fun _ => h2, ?_⟩
  ext i j
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul,
    maximallyMixed, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul,
    Fintype.card_prod, Nat.cast_mul, mul_inv_rev, Prod.ext_iff]
  by_cases hi : i.1 = j.1 <;> by_cases hj : i.2 = j.2 <;> simp [hi, hj, mul_comm]

/-- Support containment is reflexive. -/
@[category API, AMS 15 81]
theorem SupportContained.refl {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    SupportContained ρ ρ :=
  fun _ hv => hv

/-- Every matrix has its support contained in the support of a positive definite matrix. -/
@[category API, AMS 15 81]
theorem supportContained_of_posDef {ι : Type*} [Fintype ι] {ρ σ : Matrix ι ι ℂ}
    (hσ : σ.PosDef) : SupportContained ρ σ := by
  intro v hv
  have hv0 : v = 0 := by
    by_contra hne
    have hpos := hσ.re_dotProduct_pos hne
    simp [hv] at hpos
  simp [hv0]

/-- Every matrix has its support contained in the maximally mixed state. -/
@[category API, AMS 15 81]
theorem supportContained_maximallyMixed {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : Matrix ι ι ℂ) : SupportContained ρ (maximallyMixed ι) :=
  supportContained_of_posDef (posDef_maximallyMixed ι)

/-- The functional calculus acts on eigenvectors by applying `f` to the eigenvalue. -/
@[category API, AMS 15 81]
theorem cfc_mulVec_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) {v : ι → ℂ} {c : ℝ}
    (hv : A *ᵥ v = (c : ℂ) • v) :
    cfc f A *ᵥ v = (f c : ℂ) • v := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hUstar : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hcfc : cfc f A = U * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * star U := by
    simpa [U, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hA.cfc_eq f
  set w : ι → ℂ := star U *ᵥ v
  have hw : Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ w = (c : ℂ) • w := by
    have h1 := congrArg (star U *ᵥ ·) hv
    rw [hspec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUstar,
      Matrix.one_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h1
    exact h1
  have hfw : Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *ᵥ w = (f c : ℂ) • w := by
    ext i
    have hi := congrFun hw i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi ⊢
    by_cases hwi : w i = 0
    · simp [hwi]
    · have heq : hA.eigenvalues i = c := by
        exact_mod_cast mul_right_cancel₀ hwi hi
      rw [heq]
  rw [hcfc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change U *ᵥ (Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *ᵥ w) = (f c : ℂ) • v
  rw [hfw, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUUstar, Matrix.one_mulVec]

/-- Functional calculus on a real diagonal matrix applies `f` entrywise. -/
@[category API, AMS 15 81]
theorem cfc_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal (fun i => (d i : ℂ))) = Matrix.diagonal (fun i => (f (d i) : ℂ)) := by
  have hA : (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian := by
    ext i j
    by_cases h : i = j <;> simp [h, eq_comm]
  ext i j
  have hcol := cfc_mulVec_of_mulVec hA f (v := Pi.single j 1) (c := d j) (by
    ext k
    by_cases hk : k = j <;> simp [Matrix.mulVec_diagonal, hk])
  have hij := congrFun hcol i
  by_cases h : i = j <;>
    simpa [Matrix.mulVec_single_one, Matrix.diagonal_apply, Pi.single_apply, h] using hij

/-- A Hermitian idempotent has eigenvalues in $\{0, 1\}$, so `cfc Real.log` vanishes on it. -/
@[category API, AMS 15 81]
theorem cfc_log_eq_zero_of_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hidem : P * P = P) :
    cfc Real.log P = 0 := by
  rw [hP.cfc_eq Real.log]
  have hlog : (RCLike.ofReal ∘ Real.log ∘ hP.eigenvalues : ι → ℂ) = 0 := by
    ext i
    have hv := hP.mulVec_eigenvectorBasis i
    have hv2 : (P * P) *ᵥ ⇑(hP.eigenvectorBasis i) =
        (hP.eigenvalues i * hP.eigenvalues i) • ⇑(hP.eigenvectorBasis i) := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
    rw [hidem, hv] at hv2
    have hne : (⇑(hP.eigenvectorBasis i) : ι → ℂ) ≠ 0 := by
      intro h0
      have hnorm := hP.eigenvectorBasis.orthonormal.1 i
      have h0' : hP.eigenvectorBasis i = 0 := by ext k; exact congrFun h0 k
      simp [h0'] at hnorm
    have hsq : hP.eigenvalues i * hP.eigenvalues i = hP.eigenvalues i :=
      smul_left_injective ℝ hne hv2.symm
    have h01 : hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := by
      have : hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h1
      · left; exact h0
      · right; linarith
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [Matrix.IsHermitian.cfc, hlog]
  simp

/-- The quantum relative entropy of a state with itself is `0`. -/
@[category API, AMS 15 81 94]
theorem quantumRelativeEntropy_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) : quantumRelativeEntropy ρ ρ = 0 := by
  simp [quantumRelativeEntropy, SupportContained.refl, quantumRelativeEntropyReal]

/-- Spectral formula for the quantum relative entropy of positive semidefinite matrices:
$$\operatorname{Re}\operatorname{Tr}[\rho(\log \rho - \log \sigma)] =
  \sum_{i, j} |W_{ij}|^2 \, \lambda_i (\log \lambda_i - \log \mu_j),$$
where $W = U_\rho^* U_\sigma$ is the unitary overlap matrix between eigenbases. -/
@[category API, AMS 15 81 94]
theorem quantumRelativeEntropyReal_eq_spectral_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    quantumRelativeEntropyReal ρ σ =
      ∑ i : ι, ∑ j : ι,
        Complex.normSq (((star (hρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) *
          (hσ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) i j) *
        (hρ.isHermitian.eigenvalues i *
          (Real.log (hρ.isHermitian.eigenvalues i) - Real.log (hσ.isHermitian.eigenvalues j))) := by
  set U : Matrix ι ι ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  set V : Matrix ι ι ℂ := ↑hσ.isHermitian.eigenvectorUnitary
  set W : Matrix ι ι ℂ := star U * V
  set lam := hρ.isHermitian.eigenvalues
  set mu := hσ.isHermitian.eigenvalues
  have hUstar : star U * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  have hVVstar : V * star V = 1 := Unitary.coe_mul_star_self hσ.isHermitian.eigenvectorUnitary
  have hWrow : ∀ i : ι, ∑ j : ι, Complex.normSq (W i j) = 1 := by
    intro i
    have hWmul : W * star W = 1 := by
      calc W * star W = star U * (V * star V) * U := by simp [W, Matrix.mul_assoc]
        _ = star U * 1 * U := by rw [hVVstar]
        _ = 1 := by simp [hUstar]
    have hii := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hWmul
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at hii
    rw [← hii]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : W i j * star (W i j) = (Complex.normSq (W i j) : ℂ) := Complex.mul_conj (W i j)
    simpa using (congrArg Complex.re this).symm
  have hρ_spec : ρ = U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hρ.isHermitian.spectral_theorem
  have hlogρ : cfc Real.log ρ = U * Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * star U := by
    simpa [U, lam, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hρ.isHermitian.cfc_eq Real.log
  have hlogσ : cfc Real.log σ = V * Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * star V := by
    simpa [V, mu, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hσ.isHermitian.cfc_eq Real.log
  have htr1 : (ρ * cfc Real.log ρ).trace.re = ∑ i : ι, lam i * Real.log (lam i) := by
    have hmul : ρ * cfc Real.log ρ =
        U * Matrix.diagonal (fun i => ((lam i * Real.log (lam i) : ℝ) : ℂ)) * star U := by
      rw [hlogρ, hρ_spec]
      calc U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U *
            (U * Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * star U)
          = U * Matrix.diagonal (fun i => (lam i : ℂ)) * (star U * U) *
            Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * star U := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (lam i : ℂ)) *
            Matrix.diagonal (fun i => (Real.log (lam i) : ℂ))) * star U := by
              rw [hUstar, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((lam i * Real.log (lam i) : ℝ) : ℂ)) * star U := by
              rw [Matrix.diagonal_mul_diagonal]; simp
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUstar, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    simp
  have htr2 : (ρ * cfc Real.log σ).trace.re =
      ∑ i : ι, ∑ j : ι, Complex.normSq (W i j) * (lam i * Real.log (mu j)) := by
    have hcyc : (ρ * cfc Real.log σ).trace =
        (Matrix.diagonal (fun i => (lam i : ℂ)) * W *
          Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * star W).trace := by
      rw [hlogσ, hρ_spec]
      calc (U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U *
              (V * Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * star V)).trace
          = (U * (Matrix.diagonal (fun i => (lam i : ℂ)) * star U *
              V * Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * star V)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (lam i : ℂ)) * star U *
              V * Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * star V * U).trace := by
              rw [Matrix.trace_mul_comm U]
        _ = (Matrix.diagonal (fun i => (lam i : ℂ)) * W *
              Matrix.diagonal (fun j => (Real.log (mu j) : ℂ)) * star W).trace := by
              simp [W, Matrix.mul_assoc]
    rw [hcyc, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq',
      Matrix.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hWsq : (W i j) * star (W i j) = (Complex.normSq (W i j) : ℂ) := Complex.mul_conj (W i j)
    have hre : ((lam i : ℂ) * W i j * (Real.log (mu j) : ℂ) * star (W i j)) =
        ((Complex.normSq (W i j) * (lam i * Real.log (mu j)) : ℝ) : ℂ) := by
      calc (lam i : ℂ) * W i j * (Real.log (mu j) : ℂ) * star (W i j)
          = (W i j * star (W i j)) * ((lam i : ℂ) * (Real.log (mu j) : ℂ)) := by ring
        _ = (Complex.normSq (W i j) : ℂ) * ((lam i : ℂ) * (Real.log (mu j) : ℂ)) := by rw [hWsq]
        _ = ((Complex.normSq (W i j) * (lam i * Real.log (mu j)) : ℝ) : ℂ) := by push_cast; ring
    rw [hre, Complex.ofReal_re]
  rw [quantumRelativeEntropyReal, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, htr1, htr2]
  have htr1' : ∑ i : ι, lam i * Real.log (lam i) =
      ∑ i : ι, ∑ j : ι, Complex.normSq (W i j) * (lam i * Real.log (lam i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hWrow i, one_mul]
  rw [htr1', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Klein's inequality** (finite form): for density matrices $\rho, \sigma$ with
$\ker \sigma \subseteq \ker \rho$, we have
$\operatorname{Re}\operatorname{Tr}[\rho(\log \rho - \log \sigma)] \ge 0$. -/
@[category API, AMS 15 81 94]
theorem quantumRelativeEntropyReal_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hsupp : SupportContained ρ σ) : 0 ≤ quantumRelativeEntropyReal ρ σ := by
  rw [quantumRelativeEntropyReal_eq_spectral_sum hρ.1 hσ.1]
  set U : Matrix ι ι ℂ := ↑hρ.1.isHermitian.eigenvectorUnitary
  set V : Matrix ι ι ℂ := ↑hσ.1.isHermitian.eigenvectorUnitary
  set W : Matrix ι ι ℂ := star U * V
  set lam := hρ.1.isHermitian.eigenvalues
  set mu := hσ.1.isHermitian.eigenvalues
  have hlam_nn : ∀ i, 0 ≤ lam i := hρ.1.eigenvalues_nonneg
  have hmu_nn : ∀ j, 0 ≤ mu j := hσ.1.eigenvalues_nonneg
  have hUstar : star U * U = 1 := Unitary.coe_star_mul_self hρ.1.isHermitian.eigenvectorUnitary
  have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hρ.1.isHermitian.eigenvectorUnitary
  have hVstar : star V * V = 1 := Unitary.coe_star_mul_self hσ.1.isHermitian.eigenvectorUnitary
  have hVVstar : V * star V = 1 := Unitary.coe_mul_star_self hσ.1.isHermitian.eigenvectorUnitary
  have hWrow : ∀ i : ι, ∑ j : ι, Complex.normSq (W i j) = 1 := by
    intro i
    have hWmul : W * star W = 1 := by
      calc W * star W = star U * (V * star V) * U := by simp [W, Matrix.mul_assoc]
        _ = star U * 1 * U := by rw [hVVstar]
        _ = 1 := by simp [hUstar]
    have hii := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hWmul
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at hii
    rw [← hii]
    refine Finset.sum_congr rfl fun j _ => ?_
    simpa using (congrArg Complex.re (Complex.mul_conj (W i j))).symm
  have hWcol : ∀ j : ι, ∑ i : ι, Complex.normSq (W i j) = 1 := by
    intro j
    have hWmul : star W * W = 1 := by
      calc star W * W = star V * (U * star U) * V := by simp [W, Matrix.mul_assoc]
        _ = star V * 1 * V := by rw [hUUstar]
        _ = 1 := by simp [hVstar]
    have hjj := congrArg (fun M : Matrix ι ι ℂ => (M j j).re) hWmul
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at hjj
    rw [← hjj]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa [mul_comm] using (congrArg Complex.re (Complex.mul_conj (W i j))).symm
  have hρ_spec : ρ = U * Matrix.diagonal (fun k => (lam k : ℂ)) * star U := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hρ.1.isHermitian.spectral_theorem
  have hterm : ∀ i j : ι, Complex.normSq (W i j) * (lam i - mu j) ≤
      Complex.normSq (W i j) * (lam i * (Real.log (lam i) - Real.log (mu j))) := by
    intro i j
    by_cases hlam0 : lam i = 0
    · rw [hlam0]
      have h1 : 0 ≤ Complex.normSq (W i j) := Complex.normSq_nonneg _
      have h2 : 0 ≤ mu j := hmu_nn j
      nlinarith
    · have hlampos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm hlam0)
      by_cases hmu0 : mu j = 0
      · have hσv : σ *ᵥ ⇑(hσ.1.isHermitian.eigenvectorBasis j) = 0 := by
          rw [hσ.1.isHermitian.mulVec_eigenvectorBasis j]
          change mu j • ⇑(hσ.1.isHermitian.eigenvectorBasis j) = 0
          rw [hmu0, zero_smul]
        have hρv : ρ *ᵥ ⇑(hσ.1.isHermitian.eigenvectorBasis j) = 0 := hsupp _ hσv
        have hUρ : star U * ρ = Matrix.diagonal (fun k => (lam k : ℂ)) * star U := by
          calc star U * ρ = star U * (U * Matrix.diagonal (fun k => (lam k : ℂ)) * star U) := by
                rw [← hρ_spec]
            _ = (star U * U) * Matrix.diagonal (fun k => (lam k : ℂ)) * star U := by
                simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal (fun k => (lam k : ℂ)) * star U := by
                rw [hUstar, Matrix.one_mul]
        have hWij : (lam i : ℂ) * W i j = 0 := by
          have h1 : (star U * ρ) *ᵥ ⇑(hσ.1.isHermitian.eigenvectorBasis j) = 0 := by
            rw [← Matrix.mulVec_mulVec, hρv, Matrix.mulVec_zero]
          rw [hUρ] at h1
          have hcolV : V *ᵥ Pi.single j 1 = ⇑(hσ.1.isHermitian.eigenvectorBasis j) :=
            hσ.1.isHermitian.eigenvectorUnitary_mulVec j
          rw [← hcolV, Matrix.mulVec_mulVec, Matrix.mul_assoc] at h1
          have hi := congrFun h1 i
          rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.diagonal_mul] at hi
          simpa [W] using hi
        have hW0 : W i j = 0 :=
          (mul_eq_zero.mp hWij).resolve_left (Complex.ofReal_ne_zero.mpr hlam0)
        simp [hW0]
      · have hmupos : 0 < mu j := lt_of_le_of_ne (hmu_nn j) (Ne.symm hmu0)
        have hlog : Real.log (mu j / lam i) ≤ mu j / lam i - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hmupos hlampos)
        rw [Real.log_div hmupos.ne' hlampos.ne'] at hlog
        have hineq : lam i - mu j ≤ lam i * (Real.log (lam i) - Real.log (mu j)) := by
          have hmul := mul_le_mul_of_nonneg_left hlog hlampos.le
          have hdiv : lam i * (mu j / lam i - 1) = mu j - lam i := by field_simp
          linarith
        exact mul_le_mul_of_nonneg_left hineq (Complex.normSq_nonneg _)
  have hsum_le : ∑ i : ι, ∑ j : ι, Complex.normSq (W i j) * (lam i - mu j) ≤
      ∑ i : ι, ∑ j : ι,
        Complex.normSq (W i j) * (lam i * (Real.log (lam i) - Real.log (mu j))) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  have htrρ : ∑ i : ι, lam i = 1 := by
    have := congrArg Complex.re (hρ.1.isHermitian.trace_eq_sum_eigenvalues)
    simpa [hρ.2, Complex.re_sum, lam] using this.symm
  have htrσ : ∑ j : ι, mu j = 1 := by
    have := congrArg Complex.re (hσ.1.isHermitian.trace_eq_sum_eigenvalues)
    simpa [hσ.2, Complex.re_sum, mu] using this.symm
  have hzero : ∑ i : ι, ∑ j : ι, Complex.normSq (W i j) * (lam i - mu j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i : ι, ∑ j : ι, Complex.normSq (W i j) * lam i = 1 := by
      simp only [← Finset.sum_mul, hWrow, one_mul, htrρ]
    have h2 : ∑ i : ι, ∑ j : ι, Complex.normSq (W i j) * mu j = 1 := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hWcol, one_mul, htrσ]
    linarith
  linarith

/-- **Klein's inequality**: the quantum relative entropy of two density matrices is nonnegative. -/
@[category API, AMS 15 81 94]
theorem quantumRelativeEntropy_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    0 ≤ quantumRelativeEntropy ρ σ := by
  classical
  unfold quantumRelativeEntropy
  split_ifs with h
  · exact_mod_cast quantumRelativeEntropyReal_nonneg hρ hσ h
  · exact le_top

/-- The relative entropy of entanglement of any density matrix is nonnegative. -/
@[category API, AMS 15 81 94]
theorem relativeEntropyOfEntanglement_nonneg {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {ρ : Matrix (n × m) (n × m) ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ relativeEntropyOfEntanglement ρ := by
  apply Real.sInf_nonneg
  rintro x ⟨σ, hσ, hx⟩
  have hnn : (0 : EReal) ≤ (x : EReal) := hx ▸ quantumRelativeEntropy_nonneg hρ hσ.isDensityMatrix
  exact_mod_cast hnn

/-- Every separable state has zero relative entropy of entanglement. -/
@[category API, AMS 15 81 94]
theorem relativeEntropyOfEntanglement_eq_zero_of_isSeparable {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {ρ : Matrix (n × m) (n × m) ℂ} (hρ : IsSeparable ρ) :
    relativeEntropyOfEntanglement ρ = 0 := by
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨ρ, hρ, by simpa using quantumRelativeEntropy_self ρ⟩
    rintro x ⟨σ, hσ, hx⟩
    have hnn : (0 : EReal) ≤ (x : EReal) :=
      hx ▸ quantumRelativeEntropy_nonneg hρ.isDensityMatrix hσ.isDensityMatrix
    exact_mod_cast hnn
  · exact relativeEntropyOfEntanglement_nonneg hρ.isDensityMatrix

/-- Since every separable state is PPT, the PPT relative entropy of entanglement is at most the
separable relative entropy of entanglement. -/
@[category API, AMS 15 81 94]
theorem relativeEntropyOfEntanglementPPT_le {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {ρ : Matrix (n × m) (n × m) ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyOfEntanglementPPT ρ ≤ relativeEntropyOfEntanglement ρ := by
  have : Nonempty (n × m) := hρ.nonempty
  have : Nonempty n := ⟨(Classical.arbitrary (n × m)).1⟩
  have : Nonempty m := ⟨(Classical.arbitrary (n × m)).2⟩
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro x ⟨σ, hσ, -, hx⟩
    have hnn : (0 : EReal) ≤ (x : EReal) := hx ▸ quantumRelativeEntropy_nonneg hρ hσ
    exact_mod_cast hnn
  · refine ⟨quantumRelativeEntropyReal ρ (maximallyMixed (n × m)),
      maximallyMixed (n × m), isSeparable_maximallyMixed n m, ?_⟩
    simp [quantumRelativeEntropy, supportContained_maximallyMixed]
  · rintro x ⟨σ, hσ, hx⟩
    exact ⟨σ, hσ.isDensityMatrix, hσ.isPPT, hx⟩

/-! ## Tests -/

/-- A product of density matrices is separable. -/
@[category test, AMS 15 81]
theorem isSeparable_kronecker {n m : Type*} [Fintype n] [Fintype m]
    {α : Matrix n n ℂ} {β : Matrix m m ℂ} (hα : IsDensityMatrix α)
    (hβ : IsDensityMatrix β) : IsSeparable (α ⊗ₖ β) :=
  ⟨1, fun _ => 1, fun _ => α, fun _ => β, fun _ => zero_le_one, by simp, fun _ => hα,
    fun _ => hβ, by simp⟩

/-- A unit vector defines a pure density matrix. -/
@[category test, AMS 15 81]
theorem isDensityMatrix_pureState {ι : Type*} [Fintype ι] {ψ : ι → ℂ}
    (hψ : ∑ i, Complex.normSq (ψ i) = 1) : IsDensityMatrix (pureState ψ) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ, ?_⟩
  simp only [pureState, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.mul_conj]
  exact_mod_cast hψ

/-- Every Bell-diagonal state with nonnegative weights summing to `1` is a density matrix. -/
@[category test, AMS 15 81]
theorem isDensityMatrix_bellDiagonalState {p : Fin 4 → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hsum : ∑ k, p k = 1) : IsDensityMatrix (bellDiagonalState p) := by
  have hnorm : ∀ k : Fin 4, ∑ i : Fin 2 × Fin 2, Complex.normSq (bellVec k i) = 1 := by
    intro k
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    fin_cases k <;>
      simp [bellVec, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_ofReal] <;>
      nlinarith
  refine ⟨Matrix.posSemidef_sum _ fun k _ =>
      (isDensityMatrix_pureState (hnorm k)).1.smul (hp k), ?_⟩
  simp only [bellDiagonalState, Matrix.trace_sum, Matrix.trace_smul,
    fun k => (isDensityMatrix_pureState (hnorm k)).2, Complex.real_smul, mul_one]
  exact_mod_cast hsum

/-- The state $\frac{1}{2}|00\rangle\langle 00| + \frac{1}{2}|11\rangle\langle 11|$ is separable. -/
@[category test, AMS 15 81]
theorem isSeparable_bellClosestSep : IsSeparable bellClosestSep := by
  refine ⟨2, ![1 / 2, 1 / 2],
    ![Matrix.single 0 0 1, Matrix.single 1 1 1],
    ![Matrix.single 0 0 1, Matrix.single 1 1 1],
    fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two],
    fun i => by fin_cases i <;> exact isDensityMatrix_single_diag_one _,
    fun i => by fin_cases i <;> exact isDensityMatrix_single_diag_one _, ?_⟩
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [bellClosestSep, Fin.sum_univ_two, Complex.real_smul]

/-- Closed-form evaluation on a singular pair: the quantum relative entropy of the Bell state
$|\Phi^+\rangle\langle\Phi^+|$ with respect to the rank-$2$ separable state
$\frac{1}{2}|00\rangle\langle 00| + \frac{1}{2}|11\rangle\langle 11|$ equals $\ln 2$. -/
@[category test, AMS 15 81 94]
theorem quantumRelativeEntropy_bellState_bellClosestSep :
    quantumRelativeEntropy (pureState (bellVec 0)) bellClosestSep = (Real.log 2 : EReal) := by
  have hsupp : SupportContained (pureState (bellVec 0)) bellClosestSep := by
    intro v hv
    have h00 : v (0, 0) = 0 := by
      have h := congrFun hv (0, 0)
      simp [bellClosestSep, Matrix.mulVec_diagonal] at h
      exact h
    have h11 : v (1, 1) = 0 := by
      have h := congrFun hv (1, 1)
      simp [bellClosestSep, Matrix.mulVec_diagonal] at h
      exact h
    ext p
    simp [pureState, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, bellVec, h00, h11]
  have hidem : pureState (bellVec 0) * pureState (bellVec 0) = pureState (bellVec 0) := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by positivity
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [pureState, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, bellVec]
    all_goals (field_simp; linear_combination -hsq)
  have hlog0 : cfc Real.log (pureState (bellVec 0)) = 0 :=
    cfc_log_eq_zero_of_idempotent (Matrix.posSemidef_vecMulVec_self_star _).isHermitian hidem
  have hlogσ : cfc Real.log bellClosestSep =
      Matrix.diagonal (fun p : Fin 2 × Fin 2 =>
        ((Real.log (if p = (0, 0) ∨ p = (1, 1) then (1 / 2 : ℝ) else 0) : ℝ) : ℂ)) := by
    have hdiag : bellClosestSep = Matrix.diagonal (fun p : Fin 2 × Fin 2 =>
        ((if p = (0, 0) ∨ p = (1, 1) then (1 / 2 : ℝ) else 0 : ℝ) : ℂ)) := by
      unfold bellClosestSep
      congr 1
      ext p
      split_ifs <;> simp
    rw [hdiag, cfc_diagonal]
  rw [quantumRelativeEntropy, ite_eq_left hsupp]
  congr 1
  rw [quantumRelativeEntropyReal, hlog0, zero_sub, hlogσ]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    pureState, Matrix.vecMulVec_apply, Pi.star_apply, bellVec]
  norm_num
  have h12 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h12, one_div, Real.log_inv]
  ring

/-- Upper bound sanity check: $E_R(|\Phi^+\rangle\langle\Phi^+|) \le \ln 2$. -/
@[category test, AMS 15 81 94]
theorem relativeEntropyOfEntanglement_bellState_le :
    relativeEntropyOfEntanglement (pureState (bellVec 0)) ≤ Real.log 2 := by
  have hnorm : ∑ i : Fin 2 × Fin 2, Complex.normSq (bellVec 0 i) = 1 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp [bellVec, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_ofReal]
    nlinarith
  refine csInf_le ⟨0, ?_⟩ ⟨bellClosestSep, isSeparable_bellClosestSep,
    quantumRelativeEntropy_bellState_bellClosestSep⟩
  rintro x ⟨σ, hσ, hx⟩
  have hnn : (0 : EReal) ≤ (x : EReal) :=
    hx ▸ quantumRelativeEntropy_nonneg (isDensityMatrix_pureState hnorm) hσ.isDensityMatrix
  exact_mod_cast hnn

/-- The reduced state of the Bell state $|\Phi^+\rangle$ has von Neumann entropy $\ln 2$. -/
@[category test, AMS 15 81 94]
theorem vonNeumannEntropy_partialTraceB_bellState :
    vonNeumannEntropy (partialTraceB (pureState (bellVec 0))) = Real.log 2 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hpt : partialTraceB (pureState (bellVec 0)) =
      Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [partialTraceB, pureState, Matrix.vecMulVec_apply, Pi.star_apply, bellVec]
    all_goals (
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by positivity
      field_simp; linear_combination -hsq)
  rw [vonNeumannEntropy, hpt, cfc_diagonal]
  have hmul : (Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) *
      Matrix.diagonal (fun _ : Fin 2 => ((Real.log (1 / 2) : ℝ) : ℂ))).trace =
      ((2 * ((1 / 2 : ℝ) * Real.log (1 / 2)) : ℝ) : ℂ) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
    push_cast; ring
  rw [hmul, Complex.ofReal_re, one_div, Real.log_inv]
  ring

/-- Singular support test: $S(|\Phi^+\rangle\langle\Phi^+| \, \| \, |00\rangle\langle 00|) = +\infty$
because $|11\rangle \in \ker(|00\rangle\langle 00|) \setminus \ker(|\Phi^+\rangle\langle\Phi^+|)$. -/
@[category test, AMS 15 81 94]
theorem quantumRelativeEntropy_bellState_zeroZero_eq_top :
    quantumRelativeEntropy (pureState (bellVec 0))
      (Matrix.single ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2)) 1) = ⊤ := by
  classical
  rw [quantumRelativeEntropy, ite_eq_right]
  intro hsupp
  exfalso
  let v : Fin 2 × Fin 2 → ℂ := Pi.single (1, 1) 1
  have hσv : Matrix.single ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ) *ᵥ v = 0 := by
    ext p
    simp [v, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.single_apply]
  have hρv := congrFun (hsupp v hσv) (0, 0)
  simp [v, pureState, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two, bellVec] at hρv

/-! ## Open Quantum Problem 8 -/

/-- Unknown closed-form formula for the relative entropy of entanglement of an arbitrary two-qubit
density matrix (in nats). -/
noncomputable def relative_entropy_of_entanglement_two_qubit.answer :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ → ℝ := sorry

/--
**Open Quantum Problem 8: Qubit formula for relative entropy of entanglement.**
Find a closed formula for the relative entropy of entanglement
$$E_R(\rho) = \inf_{\sigma \in \mathrm{Sep}} S(\rho \| \sigma)$$
for an arbitrary two-qubit density matrix $\rho$ on $\mathbb{C}^2 \otimes \mathbb{C}^2$.

See [VP98, KW05, MI08, FG11]. Because $\mathrm{Sep} = \mathrm{PPT}$ for two qubits
(`relative_entropy_of_entanglement_two_qubit.variants.eq_ppt`), minimizing over separable states
and minimizing over PPT states yield the same quantity.
-/
@[category research open, question value, AMS 15 81 94]
theorem relative_entropy_of_entanglement_two_qubit
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hρ : IsDensityMatrix ρ) :
    relativeEntropyOfEntanglement ρ = relative_entropy_of_entanglement_two_qubit.answer ρ := by
  sorry

/-- Unknown explicit construction of a closest separable state for an arbitrary two-qubit density
matrix. -/
noncomputable def relative_entropy_of_entanglement_two_qubit.variants.closest_separable_state.answer :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := sorry

/--
**Open Quantum Problem 8 (closest separable state form).**
Explicitly determine a closest separable state $\sigma^*(\rho) \in \mathrm{Sep}$ attaining the
relative entropy of entanglement $E_R(\rho) = S(\rho \| \sigma^*(\rho))$ for an arbitrary
two-qubit density matrix $\rho$.

Note that $\sigma^*(\rho)$ is unique when $\rho$ has full rank [FG11], but need not be unique for
rank-deficient states such as Bell states [MI08].
-/
@[category research open, question value, AMS 15 81 94]
theorem relative_entropy_of_entanglement_two_qubit.variants.closest_separable_state
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hρ : IsDensityMatrix ρ) :
    let σ := relative_entropy_of_entanglement_two_qubit.variants.closest_separable_state.answer ρ
    IsSeparable σ ∧ quantumRelativeEntropy ρ σ = (relativeEntropyOfEntanglement ρ : EReal) := by
  sorry

/-! ## Known solved results and special cases -/

/--
For two-qubit states, the separable and PPT relative entropies of entanglement coincide, because
every two-qubit PPT state is separable by the Peres–Horodecki criterion [Pe96, HHH96].
-/
@[category research solved, AMS 15 81 94]
theorem relative_entropy_of_entanglement_two_qubit.variants.eq_ppt
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hρ : IsDensityMatrix ρ) :
    relativeEntropyOfEntanglement ρ = relativeEntropyOfEntanglementPPT ρ := by
  sorry

/--
**Faithfulness of the relative entropy of entanglement** [VPRK97, VP98]: a bipartite density
matrix $\rho$ has $E_R(\rho) = 0$ if and only if $\rho$ is separable.
-/
@[category research solved, AMS 15 81 94]
theorem relative_entropy_of_entanglement_two_qubit.variants.eq_zero_iff
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (ρ : Matrix (n × m) (n × m) ℂ) (hρ : IsDensityMatrix ρ) :
    relativeEntropyOfEntanglement ρ = 0 ↔ IsSeparable ρ := by
  sorry

/--
For every bipartite density matrix $\rho$, the infimum defining $E_R(\rho)$ is attained by some
closest separable state $\sigma$ [VP98].
-/
@[category research solved, AMS 15 81 94]
theorem relative_entropy_of_entanglement_two_qubit.variants.exists_closest_separable
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (ρ : Matrix (n × m) (n × m) ℂ) (hρ : IsDensityMatrix ρ) :
    ∃ σ : Matrix (n × m) (n × m) ℂ,
      IsSeparable σ ∧ quantumRelativeEntropy ρ σ = (relativeEntropyOfEntanglement ρ : EReal) := by
  sorry

/--
For every full-rank (positive definite) bipartite density matrix $\rho$, the closest separable
state minimizing $S(\rho \| \sigma)$ is unique [FG11].
-/
@[category research solved, AMS 15 81 94]
theorem relative_entropy_of_entanglement_two_qubit.variants.unique_closest_separable_of_posDef
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (ρ : Matrix (n × m) (n × m) ℂ) (hρ : IsDensityMatrix ρ) (hpos : ρ.PosDef) :
    ∃! σ : Matrix (n × m) (n × m) ℂ,
      IsSeparable σ ∧ quantumRelativeEntropy ρ σ = (relativeEntropyOfEntanglement ρ : EReal) := by
  sorry

/--
**Pure bipartite states** [VP98, Section III]: for any unit vector $\psi \in \mathbb{C}^n \otimes
\mathbb{C}^m$, the relative entropy of entanglement of $|\psi\rangle\langle\psi|$ equals the
von Neumann entropy of its reduced state $\operatorname{Tr}_B(|\psi\rangle\langle\psi|)$.
-/
@[category research solved, AMS 15 81 94]
theorem relative_entropy_of_entanglement_two_qubit.variants.pure_state
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (ψ : n × m → ℂ) (hψ : ∑ i, Complex.normSq (ψ i) = 1) :
    relativeEntropyOfEntanglement (pureState ψ) =
      vonNeumannEntropy (partialTraceB (pureState ψ)) := by
  sorry

/--
**Two-qubit Bell-diagonal states** [VPRK97, VP98]: for a Bell-diagonal state
$\rho = \sum_{k=0}^3 p_k |\Phi_k\rangle\langle\Phi_k|$ with maximum eigenvalue
$p_{\max} = \max_k p_k$,
$$E_R(\rho) = \begin{cases}
  0 & \text{if } p_{\max} \le \frac{1}{2}, \\
  \ln 2 + p_{\max} \ln p_{\max} + (1 - p_{\max}) \ln (1 - p_{\max}) & \text{if } p_{\max} > \frac{1}{2}.
\end{cases}$$
-/
@[category research solved, AMS 15 81 94]
theorem relative_entropy_of_entanglement_two_qubit.variants.bell_diagonal
    (p : Fin 4 → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) :
    let pmax := Finset.univ.sup' Finset.univ_nonempty p
    relativeEntropyOfEntanglement (bellDiagonalState p) =
      if pmax ≤ 1 / 2 then 0
      else Real.log 2 + pmax * Real.log pmax + (1 - pmax) * Real.log (1 - pmax) := by
  sorry

/--
**Two-qubit Werner states** [VP98]: for $F \in [0, 1]$, the Werner state
$\rho_W(F) = F |\Psi^-\rangle\langle\Psi^-| + \frac{1 - F}{3}(I_4 - |\Psi^-\rangle\langle\Psi^-|)$
has relative entropy of entanglement
$$E_R(\rho_W(F)) = \begin{cases}
  0 & \text{if } F \le \frac{1}{2}, \\
  \ln 2 + F \ln F + (1 - F) \ln (1 - F) & \text{if } F > \frac{1}{2}.
\end{cases}$$
-/
@[category research solved, AMS 15 81 94]
theorem relative_entropy_of_entanglement_two_qubit.variants.werner_state
    (F : ℝ) (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    relativeEntropyOfEntanglement (wernerState F) =
      if F ≤ 1 / 2 then 0
      else Real.log 2 + F * Real.log F + (1 - F) * Real.log (1 - F) := by
  let p : Fin 4 → ℝ := ![(1 - F) / 3, (1 - F) / 3, (1 - F) / 3, F]
  have hp : ∀ k, 0 ≤ p k := by intro k; fin_cases k <;> simp [p] <;> linarith
  have hsum : ∑ k, p k = 1 := by simp [p, Fin.sum_univ_four]; ring
  have hbell_id : ∑ k : Fin 4, pureState (bellVec k) = 1 := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by positivity
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [Fin.sum_univ_four, pureState, Matrix.vecMulVec_apply, Pi.star_apply, bellVec]
    all_goals (field_simp; linear_combination -hsq)
  have hwerner : wernerState F = bellDiagonalState p := by
    rw [wernerState, bellDiagonalState, Fin.sum_univ_four]
    have h1 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - pureState (bellVec 3) =
        pureState (bellVec 0) + pureState (bellVec 1) + pureState (bellVec 2) := by
      rw [← hbell_id, Fin.sum_univ_four]; abel
    rw [h1]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [smul_add]
    abel
  rw [hwerner, relative_entropy_of_entanglement_two_qubit.variants.bell_diagonal p hp hsum]
  by_cases hF : F ≤ 1 / 2
  · have hmax : Finset.univ.sup' Finset.univ_nonempty p ≤ 1 / 2 := by
      rw [Finset.sup'_le_iff]
      intro k _; fin_cases k <;> simp [p] <;> linarith
    rw [ite_eq_left hmax, ite_eq_left hF]
  · have hmax : Finset.univ.sup' Finset.univ_nonempty p = F := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro k _; fin_cases k <;> simp [p] <;> linarith
      · exact Finset.le_sup' (f := p) (Finset.mem_univ (3 : Fin 4))
    rw [hmax]

end OpenQuantumProblem8
