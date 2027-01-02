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
# Open Quantum Problem 17: Reversibility of entanglement assisted coding

For any two finite-dimensional quantum channels $S$ and $T$, let $C_E(T, S)$ denote the
entanglement-assisted capacity of $S$ for simulating $T$: the supremum of all asymptotic rates
$r \ge 0$ such that, for all sufficiently large $n$, $n$ parallel copies of $S$ together with
arbitrary shared entanglement between sender and receiver can simulate $\lfloor r n \rfloor$
parallel copies of $T$ with vanishing error in the diamond norm as $n \to \infty$.

**Problem:** Show that for nondegenerate quantum channels $S$ and $T$ (with positive
entanglement-assisted classical capacity),
$$C_E(T, S) = C_E(S, T)^{-1}.$$

Without entanglement assistance, reversibility fails dramatically: for the ideal classical $1$-bit
channel $\Delta_2$ and the ideal $1$-qubit identity channel $\mathrm{id}_2$, one has
$C(\Delta_2, \mathrm{id}_2) = 1$ while $C(\mathrm{id}_2, \Delta_2) = 0$. With entanglement
assistance, superdense coding gives $C_E(\Delta_2, \mathrm{id}_2) = 2$ and quantum teleportation
gives $C_E(\mathrm{id}_2, \Delta_2) = 1/2$.

By the Bennett–Shor–Smolin–Thapliyal (BSST) theorem [BSST99, BSST02], the entanglement-assisted
classical capacity $C_E(\Delta_2, \Phi)$ equals the single-letter formula
$$C_{EA}(\Phi) = \max_{\rho_{RA}} I(R : B)_{(\mathrm{id}_R \otimes \Phi)(\rho_{RA})},$$
where $I(R : B) = H_2(R) + H_2(B) - H_2(RB)$ is the quantum mutual information (with base-$2$
logarithms). Note that by the data-processing inequality and Schmidt decomposition, maximizing
over all bipartite density matrices $\rho_{RA}$ on $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_A}$
yields the same value as maximizing over purifications of states on $\mathbb{C}^{d_A}$.

**Solution:** The problem was solved affirmatively by Bennett, Devetak, Harrow, Shor, and Winter
[BDHSW14] and independently by Berta, Christandl, and Renner [BCR11] via the *Quantum Reverse
Shannon Theorem* (first conjectured in [BSST02]): any channel $\Phi$ can be simulated
asymptotically in the diamond norm using noiseless classical communication at rate $C_{EA}(\Phi)$
bits per channel use together with shared entanglement (specifically, embezzling states [vDH03]
for general worst-case inputs). Consequently, for all channels $S, T$ with $C_{EA}(S), C_{EA}(T)
> 0$, one has $C_E(T, S) = C_{EA}(S) / C_{EA}(T)$ and hence $C_E(T, S) = C_E(S, T)^{-1}$.

*References:*
- Open Quantum Problems, Problem 17:
  <https://oqp.iqoqi.oeaw.ac.at/reversibility-of-entanglement-assisted-coding>
- Open Quantum Problems, Solved Quantum Problems:
  <https://oqp.iqoqi.oeaw.ac.at/solved-quantum-problems>
- Formal Conjectures issue #3432:
  <https://github.com/google-deepmind/formal-conjectures/issues/3432>
- [KW05] O. Krüger and R. F. Werner, *Some open problems in quantum information theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166) (2005), Problem 17.
- [BSST99] C. H. Bennett, P. W. Shor, J. A. Smolin, and A. V. Thapliyal,
  *Entanglement-assisted classical capacity of noisy quantum channels*,
  Phys. Rev. Lett. 83, 3081 (1999),
  [arXiv:quant-ph/9904023](https://arxiv.org/abs/quant-ph/9904023).
- [BSST02] C. H. Bennett, P. W. Shor, J. A. Smolin, and A. V. Thapliyal,
  *Entanglement-assisted capacity of a quantum channel and the reverse Shannon theorem*,
  IEEE Trans. Inf. Theory 48(10), 2637–2655 (2002),
  [arXiv:quant-ph/0106052](https://arxiv.org/abs/quant-ph/0106052).
- [vDH03] W. van Dam and P. Hayden,
  *Universal entanglement transformations without communication*,
  Phys. Rev. A 67, 060302 (2003),
  [arXiv:quant-ph/0201041](https://arxiv.org/abs/quant-ph/0201041).
- [BCR11] M. Berta, M. Christandl, and R. Renner,
  *The quantum reverse Shannon theorem based on one-shot information theory*,
  Commun. Math. Phys. 306(3), 579–615 (2011),
  [arXiv:0912.3805](https://arxiv.org/abs/0912.3805).
- [BDHSW14] C. H. Bennett, I. Devetak, A. W. Harrow, P. W. Shor, and A. Winter,
  *The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels*,
  IEEE Trans. Inf. Theory 60(5), 2926–2959 (2014),
  [arXiv:0912.5537](https://arxiv.org/abs/0912.5537).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem17

/-! ### States, partial traces, and quantum channels -/

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Partial trace over the first subsystem: $\operatorname{tr}_A(X_{AB})$. -/
def partialTraceLeft {ι₁ ι₂ : Type*} [Fintype ι₁]
    (X : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) : Matrix ι₂ ι₂ ℂ :=
  fun a b => ∑ i, X (i, a) (i, b)

/-- Partial trace over the second subsystem: $\operatorname{tr}_B(X_{AB})$. -/
def partialTraceRight {ι₁ ι₂ : Type*} [Fintype ι₂]
    (X : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) : Matrix ι₁ ι₁ ℂ :=
  fun i j => ∑ a, X (i, a) (j, a)

/-- The Choi matrix $J(\Phi) = \sum_{i,j} E_{ij} \otimes \Phi(E_{ij})$ of a linear map $\Phi$. -/
def choiMatrix {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    (Φ : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  fun p q => Φ (Matrix.single p.1 q.1 1) p.2 q.2

/-- A linear map between finite-dimensional matrix algebras is a quantum channel if it is
completely positive (its Choi matrix is positive semidefinite) and trace-preserving. -/
def IsQuantumChannel {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (Φ : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) : Prop :=
  (choiMatrix Φ).PosSemidef ∧ ∀ X, (Φ X).trace = X.trace

/-- Tensor product $\Phi \otimes \Psi$ of two linear maps between matrix algebras. -/
def tensorChannel {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype κ₁]
    [DecidableEq ι₁] [DecidableEq κ₁]
    (Φ : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ)
    (Ψ : Matrix κ₁ κ₁ ℂ →ₗ[ℂ] Matrix κ₂ κ₂ ℂ) :
    Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ →ₗ[ℂ] Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ where
  toFun X := ∑ i₁, ∑ j₁, ∑ k₁, ∑ l₁,
    X (i₁, k₁) (j₁, l₁) • (Φ (Matrix.single i₁ j₁ 1) ⊗ₖ Ψ (Matrix.single k₁ l₁ 1))
  map_add' X Y := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

/-- The $n$-fold tensor power $\Phi^{\otimes n}$ of a linear map $\Phi$, acting on matrices
indexed by `Fin n → ι₁`. -/
def channelTensorPow {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (Φ : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) (n : ℕ) :
    Matrix (Fin n → ι₁) (Fin n → ι₁) ℂ →ₗ[ℂ] Matrix (Fin n → ι₂) (Fin n → ι₂) ℂ where
  toFun X p q := ∑ f : Fin n → ι₁, ∑ g : Fin n → ι₁,
    X f g * ∏ k : Fin n, Φ (Matrix.single (f k) (g k) 1) (p k) (q k)
  map_add' X Y := by
    ext p q
    change (∑ f, ∑ g, (X f g + Y f g) * _) = (∑ f, ∑ g, X f g * _) + (∑ f, ∑ g, Y f g * _)
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext p q
    change (∑ f, ∑ g, (c * X f g) * _) = c * (∑ f, ∑ g, X f g * _)
    simp [mul_assoc, Finset.mul_sum]

/-- The ideal classical $1$-bit channel $\Delta_2 : M_2(\mathbb{C}) \to M_2(\mathbb{C})$, which
completely dephases in the computational basis: $\Delta_2(X) = \operatorname{diag}(X_{00}, X_{11})$.
-/
def classicalBitChannel : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := Matrix.diagonal (Matrix.diag X)
  map_add' X Y := by
    ext i j
    by_cases h : i = j <;> simp [h]
  map_smul' c X := by
    ext i j
    by_cases h : i = j <;> simp [h]

/-- The constant (replacement) channel $X \mapsto (\operatorname{tr} X)\,\sigma$ outputting a fixed
matrix $\sigma$. -/
def replacementChannel {ι₁ ι₂ : Type*} [Fintype ι₁] (σ : Matrix ι₂ ι₂ ℂ) :
    Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ where
  toFun X := X.trace • σ
  map_add' X Y := by simp [add_smul]
  map_smul' c X := by simp [mul_smul]

/-! ### Trace norm, diamond norm, von Neumann entropy, and mutual information -/

/-- The trace norm $\|X\|_1 = \operatorname{tr}\sqrt{X^\dagger X}$. -/
noncomputable def traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  (cfc Real.sqrt (Xᴴ * X)).trace.re

/-- The diamond norm $\|\Delta\|_\diamond = \sup_\rho \|(\mathrm{id} \otimes \Delta)(\rho)\|_1$
taken over bipartite density matrices $\rho$ on $\iota_1 \times \iota_1$. For Hermitian-preserving
maps (in particular differences of quantum channels), this coincides with the completely bounded
trace norm. -/
noncomputable def diamondNorm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (Δ : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) : ℝ :=
  sSup {r : ℝ | ∃ ρ : Matrix (ι₁ × ι₁) (ι₁ × ι₁) ℂ, IsDensityMatrix ρ ∧
    r = traceNorm (tensorChannel LinearMap.id Δ ρ)}

/-- The von Neumann entropy $H_2(\rho) = -\operatorname{tr}(\rho \log_2 \rho)$ in bits, defined
via the continuous functional calculus for $x \mapsto -x \ln x$ divided by $\ln 2$. -/
noncomputable def vonNeumannEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) : ℝ :=
  (cfc Real.negMulLog ρ).trace.re / Real.log 2

/-- The quantum mutual information $I(A : B)_\rho = H_2(\rho_A) + H_2(\rho_B) - H_2(\rho_{AB})$
of a bipartite state $\rho_{AB}$, measured in bits. -/
noncomputable def quantumMutualInformation {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (ρ : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) : ℝ :=
  vonNeumannEntropy (partialTraceRight ρ) + vonNeumannEntropy (partialTraceLeft ρ) -
    vonNeumannEntropy ρ

/-- The single-letter entanglement-assisted classical capacity of a quantum channel $\Phi$,
$$C_{EA}(\Phi) = \sup_{\rho_{RA}} I(R : B)_{(\mathrm{id}_R \otimes \Phi)(\rho_{RA})}$$
in bits per channel use [BSST99, BSST02]. By the data-processing inequality and Schmidt
decomposition, this equals the supremum over purifications $\psi_{RA}$ of input states $\rho_A$. -/
noncomputable def eaClassicalCapacity {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (Φ : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) : ℝ :=
  sSup {r : ℝ | ∃ ρ : Matrix (ι₁ × ι₁) (ι₁ × ι₁) ℂ, IsDensityMatrix ρ ∧
    r = quantumMutualInformation (tensorChannel LinearMap.id Φ ρ)}

/-! ### Entanglement-assisted channel simulation and interconversion capacity -/

/-- Append a shared bipartite state $\omega_{E_A E_B}$ to an input $X_A$, grouped as
$(A \times E_A) \times E_B$ so Alice acts on $A \times E_A$ while Bob holds $E_B$. -/
def appendSharedState {ι ε : Type*} (ω : Matrix (ε × ε) (ε × ε) ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ((ι × ε) × ε) ((ι × ε) × ε) ℂ where
  toFun X p q := X p.1.1 q.1.1 * ω (p.1.2, p.2) (q.1.2, q.2)
  map_add' X Y := by
    ext p q
    change (X p.1.1 q.1.1 + Y p.1.1 q.1.1) * _ = X p.1.1 q.1.1 * _ + Y p.1.1 q.1.1 * _
    ring
  map_smul' c X := by
    ext p q
    change (c * X p.1.1 q.1.1) * _ = c * (X p.1.1 q.1.1 * _)
    ring

/-- The effective channel implemented by an entanglement-assisted simulation protocol using
shared bipartite state $\omega_{E_A E_B}$, encoding channel $\mathcal{E} : A E_A \to A'$,
resource channel $\mathcal{N} : A' \to B'$, and decoding channel $\mathcal{D} : B' E_B \to B$:
$$\mathcal{D} \circ ((\mathcal{N} \circ \mathcal{E}) \otimes \mathrm{id}_{E_B}) \circ
(-\otimes \omega_{E_A E_B}).$$
Allowing an arbitrary finite-dimensional bipartite state $\omega$ encompasses both maximally
entangled pairs and embezzling states [vDH03]. -/
def eaSimulatedChannel {ι₁ ι₂ κ₁ κ₂ ε : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ε]
    [DecidableEq ι₁] [DecidableEq κ₁] [DecidableEq ε]
    (ω : Matrix (ε × ε) (ε × ε) ℂ)
    (enc : Matrix (ι₁ × ε) (ι₁ × ε) ℂ →ₗ[ℂ] Matrix κ₁ κ₁ ℂ)
    (N : Matrix κ₁ κ₁ ℂ →ₗ[ℂ] Matrix κ₂ κ₂ ℂ)
    (dec : Matrix (κ₂ × ε) (κ₂ × ε) ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) :
    Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ :=
  dec.comp ((tensorChannel (N.comp enc) LinearMap.id).comp (appendSharedState ω))

/-- A rate $r \ge 0$ is achievable for simulating channel $T$ using channel $S$ with arbitrary
shared entanglement if, for every $\varepsilon > 0$ and all sufficiently large $n$, $n$ parallel
uses of $S$ can simulate $\lfloor r n \rfloor$ parallel uses of $T$ within diamond-norm error
$\varepsilon$. -/
def IsAchievableEARate {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂]
    (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ)
    (S : Matrix κ₁ κ₁ ℂ →ₗ[ℂ] Matrix κ₂ κ₂ ℂ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    ∃ (dE : ℕ) (ω : Matrix (Fin dE × Fin dE) (Fin dE × Fin dE) ℂ)
      (enc : Matrix ((Fin ⌊r * n⌋₊ → ι₁) × Fin dE) ((Fin ⌊r * n⌋₊ → ι₁) × Fin dE) ℂ →ₗ[ℂ]
        Matrix (Fin n → κ₁) (Fin n → κ₁) ℂ)
      (dec : Matrix ((Fin n → κ₂) × Fin dE) ((Fin n → κ₂) × Fin dE) ℂ →ₗ[ℂ]
        Matrix (Fin ⌊r * n⌋₊ → ι₂) (Fin ⌊r * n⌋₊ → ι₂) ℂ),
      IsDensityMatrix ω ∧ IsQuantumChannel enc ∧ IsQuantumChannel dec ∧
      diamondNorm (eaSimulatedChannel ω enc (channelTensorPow S n) dec -
        channelTensorPow T ⌊r * n⌋₊) ≤ ε

/-- The entanglement-assisted interconversion capacity $C_E(T, S)$ of channel $S$ for simulating
channel $T$: the supremum of all achievable entanglement-assisted rates $r$. -/
noncomputable def eaInterconversionCapacity {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂]
    (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ)
    (S : Matrix κ₁ κ₁ ℂ →ₗ[ℂ] Matrix κ₂ κ₂ ℂ) : ℝ :=
  sSup {r : ℝ | IsAchievableEARate T S r}

/-- A classical communication rate $r \ge 0$ (in bits per channel use) is achievable for
entanglement-assisted simulation of $\Phi$ if, for every $\varepsilon > 0$ and all sufficiently
large $n$, $\lfloor r n \rfloor$ uses of the ideal classical $1$-bit channel $\Delta_2$ together
with arbitrary shared entanglement can simulate $n$ uses of $\Phi$ within diamond-norm error
$\varepsilon$. -/
def IsAchievableEASimulationRate {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (Φ : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    ∃ (dE : ℕ) (ω : Matrix (Fin dE × Fin dE) (Fin dE × Fin dE) ℂ)
      (enc : Matrix ((Fin n → ι₁) × Fin dE) ((Fin n → ι₁) × Fin dE) ℂ →ₗ[ℂ]
        Matrix (Fin ⌊r * n⌋₊ → Fin 2) (Fin ⌊r * n⌋₊ → Fin 2) ℂ)
      (dec : Matrix ((Fin ⌊r * n⌋₊ → Fin 2) × Fin dE) ((Fin ⌊r * n⌋₊ → Fin 2) × Fin dE) ℂ →ₗ[ℂ]
        Matrix (Fin n → ι₂) (Fin n → ι₂) ℂ),
      IsDensityMatrix ω ∧ IsQuantumChannel enc ∧ IsQuantumChannel dec ∧
      diamondNorm (eaSimulatedChannel ω enc (channelTensorPow classicalBitChannel ⌊r * n⌋₊) dec -
        channelTensorPow Φ n) ≤ ε

/-- The entanglement-assisted classical simulation cost $S_E(\Phi)$ of a quantum channel $\Phi$:
the infimum of all achievable classical communication rates for simulating $\Phi$ with arbitrary
shared entanglement. -/
noncomputable def eaSimulationCost {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (Φ : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) : ℝ :=
  sInf {r : ℝ | IsAchievableEASimulationRate Φ r}

/-! ### Basic API and sanity tests -/

/-- $\operatorname{tr}_A(X \otimes Y) = (\operatorname{tr} X)\, Y$. -/
@[category test, AMS 15 81]
theorem partialTraceLeft_kronecker {ι₁ ι₂ : Type*} [Fintype ι₁]
    (X : Matrix ι₁ ι₁ ℂ) (Y : Matrix ι₂ ι₂ ℂ) :
    partialTraceLeft (X ⊗ₖ Y) = X.trace • Y := by
  ext a b
  simp [partialTraceLeft, Matrix.trace, Finset.sum_mul]

/-- $\operatorname{tr}_B(X \otimes Y) = (\operatorname{tr} Y)\, X$. -/
@[category test, AMS 15 81]
theorem partialTraceRight_kronecker {ι₁ ι₂ : Type*} [Fintype ι₂]
    (X : Matrix ι₁ ι₁ ℂ) (Y : Matrix ι₂ ι₂ ℂ) :
    partialTraceRight (X ⊗ₖ Y) = Y.trace • X := by
  ext i j
  simp [partialTraceRight, Matrix.trace, Finset.mul_sum, mul_comm]

/-- A tensor product of channels acts factorwise on Kronecker products. -/
@[category API, AMS 15 81]
theorem tensorChannel_kronecker {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype κ₁]
    [DecidableEq ι₁] [DecidableEq κ₁]
    (Φ : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ)
    (Ψ : Matrix κ₁ κ₁ ℂ →ₗ[ℂ] Matrix κ₂ κ₂ ℂ)
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix κ₁ κ₁ ℂ) :
    tensorChannel Φ Ψ (A ⊗ₖ B) = Φ A ⊗ₖ Ψ B := by
  have hA : A = ∑ i₁, ∑ j₁, A i₁ j₁ • Matrix.single i₁ j₁ (1 : ℂ) := by
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single A
  have hB : B = ∑ k₁, ∑ l₁, B k₁ l₁ • Matrix.single k₁ l₁ (1 : ℂ) := by
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single B
  conv_rhs => rw [hA, hB]
  ext ⟨i₂, k₂⟩ ⟨j₂, l₂⟩
  simp only [tensorChannel, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i₁ _
  apply Finset.sum_congr rfl; intro j₁ _
  apply Finset.sum_congr rfl; intro k₁ _
  apply Finset.sum_congr rfl; intro l₁ _
  ring

/-- The identity map is a quantum channel. -/
@[category API, AMS 15 81]
theorem isQuantumChannel_id {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsQuantumChannel (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) := by
  refine ⟨?_, fun _ => rfl⟩
  have hchoi : choiMatrix (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) =
      Matrix.vecMulVec (fun p : ι × ι => if p.1 = p.2 then (1 : ℂ) else 0)
        (star fun p : ι × ι => if p.1 = p.2 then (1 : ℂ) else 0) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hi : i = a <;> by_cases hj : j = b <;>
      simp [choiMatrix, Matrix.single, Matrix.vecMulVec_apply, hi, hj]
  rw [hchoi]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- The ideal classical $1$-bit channel $\Delta_2$ is a quantum channel. -/
@[category test, AMS 15 81]
theorem isQuantumChannel_classicalBitChannel : IsQuantumChannel classicalBitChannel := by
  refine ⟨?_, fun X => by simp [classicalBitChannel, Matrix.trace]⟩
  have hchoi : choiMatrix classicalBitChannel =
      Matrix.diagonal (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (1 : ℂ) else 0) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      simp [choiMatrix, classicalBitChannel, Matrix.single]
  rw [hchoi]
  exact Matrix.posSemidef_diagonal_iff.mpr fun p => by
    split_ifs <;> simp

/-- Every replacement channel outputting a density matrix is a quantum channel. -/
@[category API, AMS 15 81]
theorem isQuantumChannel_replacementChannel {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] {σ : Matrix ι₂ ι₂ ℂ} (hσ : IsDensityMatrix σ) :
    IsQuantumChannel (replacementChannel (ι₁ := ι₁) σ) := by
  refine ⟨?_, fun X => by simp [replacementChannel, hσ.2]⟩
  have hchoi : choiMatrix (replacementChannel (ι₁ := ι₁) σ) = (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ σ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases h : i = j
    · subst h
      simp [choiMatrix, replacementChannel, Matrix.trace_single_eq_same]
    · simp [choiMatrix, replacementChannel, Matrix.trace_single_eq_of_ne i j (1 : ℂ) h, h]
  rw [hchoi]
  exact Matrix.PosSemidef.one.kronecker hσ.1

/-- The $0$-th tensor power of any linear map is the identity on the $1$-dimensional matrix
algebra. -/
@[category test, AMS 15 81]
theorem channelTensorPow_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (Φ : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) (X : Matrix (Fin 0 → ι₁) (Fin 0 → ι₁) ℂ) :
    channelTensorPow Φ 0 X = fun _ _ => X Fin.elim0 Fin.elim0 := by
  ext p q
  change (∑ f : Fin 0 → ι₁, ∑ g : Fin 0 → ι₁, X f g * 1) = X Fin.elim0 Fin.elim0
  simp only [mul_one, Finset.univ_unique, Finset.sum_singleton]
  congr 1

/-- If $\Phi$ is trace-preserving, then so is $\Phi^{\otimes n}$. -/
@[category API, AMS 15 81]
theorem channelTensorPow_trace {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    {Φ : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ} (hΦ : ∀ X, (Φ X).trace = X.trace)
    (n : ℕ) (X : Matrix (Fin n → ι₁) (Fin n → ι₁) ℂ) :
    (channelTensorPow Φ n X).trace = X.trace := by
  change (∑ p : Fin n → ι₂, ∑ f : Fin n → ι₁, ∑ g : Fin n → ι₁,
    X f g * ∏ k : Fin n, Φ (Matrix.single (f k) (g k) 1) (p k) (p k)) = ∑ f, X f f
  rw [Finset.sum_comm]
  trans ∑ f : Fin n → ι₁, ∑ g : Fin n → ι₁,
      X f g * ∑ p : Fin n → ι₂, ∏ k : Fin n, Φ (Matrix.single (f k) (g k) 1) (p k) (p k)
  · apply Finset.sum_congr rfl; intro f _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro g _
    rw [← Finset.mul_sum]
  · have hprod : ∀ f g : Fin n → ι₁,
        (∑ p : Fin n → ι₂, ∏ k : Fin n, Φ (Matrix.single (f k) (g k) 1) (p k) (p k)) =
          if f = g then 1 else 0 := by
      intro f g
      let F : Fin n → ι₂ → ℂ := fun k x => Φ (Matrix.single (f k) (g k) 1) x x
      change (∑ p : Fin n → ι₂, ∏ k : Fin n, F k (p k)) = _
      rw [← Fintype.prod_sum]
      have hterm : ∀ k : Fin n, (∑ x : ι₂, F k x) = if f k = g k then 1 else 0 := by
        intro k
        change (Φ (Matrix.single (f k) (g k) 1)).trace = _
        rw [hΦ]
        by_cases h : f k = g k
        · simp [h, Matrix.trace_single_eq_same]
        · simp [h, Matrix.trace_single_eq_of_ne _ _ _ h]
      simp_rw [hterm]
      by_cases h : f = g
      · subst h; simp
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc h]
        obtain ⟨k, hk⟩ : ∃ k, f k ≠ g k := by
          by_contra hall; push Not at hall; exact h (funext hall)
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    simp_rw [hprod]
    simp [mul_ite]

/-- Any tensor power of the identity channel is the identity channel. -/
@[category API, AMS 15 81]
theorem channelTensorPow_id {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) :
    channelTensorPow (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) n = LinearMap.id := by
  ext X p q
  change (∑ f : Fin n → ι, ∑ g : Fin n → ι,
    X f g * ∏ k : Fin n, Matrix.single (f k) (g k) (1 : ℂ) (p k) (q k)) = X p q
  have hprod : ∀ f g : Fin n → ι,
      (∏ k : Fin n, Matrix.single (f k) (g k) (1 : ℂ) (p k) (q k)) =
        if f = p ∧ g = q then 1 else 0 := by
    intro f g
    by_cases h : f = p ∧ g = q
    · rcases h with ⟨rfl, rfl⟩
      simp [Matrix.single]
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc h]
      obtain ⟨k, hk⟩ : ∃ k : Fin n, f k ≠ p k ∨ g k ≠ q k := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun k => (hall k).1, funext fun k => (hall k).2⟩
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rcases hk with hk | hk <;> simp [Matrix.single, hk]
  simp_rw [hprod]
  simp [mul_ite, ite_and]

/-- The trace norm of the zero matrix is `0`. -/
@[category test, AMS 15 47]
theorem traceNorm_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    traceNorm (0 : Matrix ι ι ℂ) = 0 := by
  simp [traceNorm]

/-- The diamond norm of the zero map is `0`. -/
@[category test, AMS 15 47 81]
theorem diamondNorm_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] :
    diamondNorm (0 : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) = 0 := by
  have hzero : tensorChannel (LinearMap.id : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₁ ι₁ ℂ)
      (0 : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) = 0 := by
    ext X p q
    simp [tensorChannel]
  rw [diamondNorm]
  by_cases hne : ∃ ρ : Matrix (ι₁ × ι₁) (ι₁ × ι₁) ℂ, IsDensityMatrix ρ
  · have hset : {r : ℝ | ∃ ρ : Matrix (ι₁ × ι₁) (ι₁ × ι₁) ℂ, IsDensityMatrix ρ ∧
        r = traceNorm (tensorChannel LinearMap.id (0 : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) ρ)} =
        {0} := by
      ext r
      simp only [hzero, LinearMap.zero_apply, traceNorm_zero, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ => hr, fun hr => let ⟨ρ, hρ⟩ := hne; ⟨ρ, hρ, hr⟩⟩
    rw [hset, csSup_singleton]
  · have hemp : {r : ℝ | ∃ ρ : Matrix (ι₁ × ι₁) (ι₁ × ι₁) ℂ, IsDensityMatrix ρ ∧
        r = traceNorm (tensorChannel LinearMap.id (0 : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) ρ)} =
        ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨ρ, hρ, -⟩
      exact hne ⟨ρ, hρ⟩
    rw [hemp, Real.sSup_empty]

/-- The diamond-norm distance from any map to itself is `0`. -/
@[category API, AMS 15 47 81]
theorem diamondNorm_self_sub {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (Φ : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) :
    diamondNorm (Φ - Φ) = 0 := by
  rw [sub_self, diamondNorm_zero]

/-- Dropping a trivial $1$-dimensional ancilla factor is a linear equivalence of matrix algebras.
-/
def dropAncilla (ι : Type*) :
    Matrix (ι × Fin 1) (ι × Fin 1) ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X i j := X (i, 0) (j, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[category API, AMS 15 81]
theorem dropAncilla_apply {ι : Type*} (X : Matrix (ι × Fin 1) (ι × Fin 1) ℂ) (i j : ι) :
    dropAncilla ι X i j = X (i, 0) (j, 0) :=
  rfl

@[category API, AMS 15 81]
theorem appendSharedState_apply {ι ε : Type*} (ω : Matrix (ε × ε) (ε × ε) ℂ)
    (X : Matrix ι ι ℂ) (p q : (ι × ε) × ε) :
    appendSharedState ω X p q = X p.1.1 q.1.1 * ω (p.1.2, p.2) (q.1.2, q.2) :=
  rfl

/-- Dropping a trivial $1$-dimensional ancilla factor is a quantum channel. -/
@[category API, AMS 15 81]
theorem isQuantumChannel_dropAncilla {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsQuantumChannel (dropAncilla ι) := by
  refine ⟨?_, fun X => by simp [Matrix.trace, dropAncilla_apply, Fintype.sum_prod_type]⟩
  have hchoi : choiMatrix (dropAncilla ι) =
      Matrix.vecMulVec (fun p : (ι × Fin 1) × ι => if p.1.1 = p.2 then (1 : ℂ) else 0)
        (star fun p : (ι × Fin 1) × ι => if p.1.1 = p.2 then (1 : ℂ) else 0) := by
    ext ⟨⟨i, e⟩, a⟩ ⟨⟨j, f⟩, b⟩
    have he : e = 0 := Subsingleton.elim e 0
    have hf : f = 0 := Subsingleton.elim f 0
    subst he hf
    by_cases hi : i = a <;> by_cases hj : j = b <;>
      simp [choiMatrix, dropAncilla_apply, Matrix.single, Matrix.vecMulVec_apply, hi, hj]
  rw [hchoi]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- With a $1$-dimensional trivial shared state and identity encoding/decoding, `eaSimulatedChannel`
reproduces the underlying channel exactly. -/
@[category API, AMS 15 81 94]
theorem eaSimulatedChannel_trivial {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (N : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) :
    eaSimulatedChannel (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
      (dropAncilla ι₁) N (dropAncilla ι₂) = N := by
  ext X a b
  have hX : X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ) := by
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single X
  conv_rhs => rw [hX]
  have hsingle : ∀ i j : ι₁,
      dropAncilla ι₁ (Matrix.single (i, (0 : Fin 1)) (j, (0 : Fin 1)) (1 : ℂ)) =
        Matrix.single i j 1 := by
    intro i j
    ext r c
    simp [dropAncilla_apply, Matrix.single]
  simp only [eaSimulatedChannel, LinearMap.comp_apply, dropAncilla_apply, tensorChannel,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_coe, id_eq, Fintype.sum_prod_type,
    Fin.sum_univ_one, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_smul,
    appendSharedState_apply, hsingle]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have h1 : (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) (0, 0) (0, 0) = 1 := rfl
  simp [h1]

/-- A rank-$1$ computational-basis projector is a density matrix. -/
@[category API, AMS 15 81]
theorem isDensityMatrix_single_diag_one {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι) :
    IsDensityMatrix (Matrix.single u u (1 : ℂ)) := by
  refine ⟨?_, Matrix.trace_single_eq_same _ _⟩
  rw [← Matrix.diagonal_single]
  exact Matrix.posSemidef_diagonal_iff.mpr fun j => by
    by_cases h : u = j <;> simp [h, eq_comm]

/-- The $d$-dimensional maximally mixed state $\frac{1}{d} I_d$ is a density matrix for $d > 0$. -/
@[category API, AMS 15 81]
theorem isDensityMatrix_maximallyMixed {d : ℕ} (hd : 0 < d) :
    IsDensityMatrix ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg d)), ?_⟩
  simp [Matrix.trace_smul, Complex.real_smul, hd0]

/-- Rate $0$ is always achievable for simulating any channel $T$ using any trace-preserving
channel $S$ on a nonempty input space. -/
@[category API, AMS 15 81 94]
theorem isAchievableEARate_zero {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂]
    [Nonempty κ₁]
    (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ)
    (S : Matrix κ₁ κ₁ ℂ →ₗ[ℂ] Matrix κ₂ κ₂ ℂ) (hS : IsQuantumChannel S) :
    IsAchievableEARate T S 0 := by
  refine ⟨le_refl 0, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have hfloor : ⌊(0 : ℝ) * (n : ℝ)⌋₊ = 0 := by simp
  rw [hfloor]
  let f₀ : Fin n → κ₁ := fun _ => Classical.arbitrary κ₁
  let enc := replacementChannel (ι₁ := (Fin 0 → ι₁) × Fin 1) (Matrix.single f₀ f₀ (1 : ℂ))
  let dec := replacementChannel (ι₁ := (Fin n → κ₂) × Fin 1)
    (1 : Matrix (Fin 0 → ι₂) (Fin 0 → ι₂) ℂ)
  have h1 : IsDensityMatrix (1 : Matrix (Fin 0 → ι₂) (Fin 0 → ι₂) ℂ) :=
    ⟨Matrix.PosSemidef.one, by simp⟩
  refine ⟨1, 1, enc, dec, ⟨Matrix.PosSemidef.one, by simp⟩,
    isQuantumChannel_replacementChannel (isDensityMatrix_single_diag_one f₀),
    isQuantumChannel_replacementChannel h1, ?_⟩
  have heq : eaSimulatedChannel (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
      enc (channelTensorPow S n) dec = channelTensorPow T 0 := by
    ext X p q
    rw [channelTensorPow_zero]
    have htr : (channelTensorPow S n (Matrix.single f₀ f₀ 1)).trace = 1 := by
      rw [channelTensorPow_trace hS.2, Matrix.trace_single_eq_same]
    have h1eq : (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) (0, 0) (0, 0) = 1 := rfl
    have hpeq : p = q := Subsingleton.elim p q
    subst hpeq
    simp only [eaSimulatedChannel, LinearMap.comp_apply, tensorChannel, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.id_coe, id_eq, Fintype.sum_prod_type, Fin.sum_univ_one,
      appendSharedState_apply, h1eq, mul_one, dec, replacementChannel, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_eq, Matrix.trace_sum, Matrix.trace_smul,
      Matrix.trace_kronecker, Matrix.trace_single_eq_same]
    have huniq : ∀ f : Fin 0 → ι₁, f = Fin.elim0 := fun f => Subsingleton.elim f Fin.elim0
    simp only [Finset.univ_unique, Finset.sum_singleton, huniq]
    simp [enc, replacementChannel, Matrix.trace_single_eq_same, htr]
  rw [heq, diamondNorm_self_sub]
  exact hε.le

/-- Every quantum channel can simulate itself at rate $1$ with zero error. -/
@[category API, AMS 15 81 94]
theorem isAchievableEARate_self_one {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (S : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) :
    IsAchievableEARate S S 1 := by
  refine ⟨zero_le_one, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have hfloor : ⌊(1 : ℝ) * (n : ℝ)⌋₊ = n := by simp
  rw [hfloor]
  refine ⟨1, 1, dropAncilla (Fin n → ι₁), dropAncilla (Fin n → ι₂),
    ⟨Matrix.PosSemidef.one, by simp⟩,
    isQuantumChannel_dropAncilla, isQuantumChannel_dropAncilla, ?_⟩
  rw [eaSimulatedChannel_trivial, diamondNorm_self_sub]
  exact hε.le

/-- The ideal classical $1$-bit channel can simulate itself at classical communication rate $1$. -/
@[category test, AMS 15 81 94]
theorem isAchievableEASimulationRate_classicalBitChannel_one :
    IsAchievableEASimulationRate classicalBitChannel 1 := by
  refine ⟨zero_le_one, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have hfloor : ⌊(1 : ℝ) * (n : ℝ)⌋₊ = n := by simp
  rw [hfloor]
  refine ⟨1, 1, dropAncilla (Fin n → Fin 2), dropAncilla (Fin n → Fin 2),
    ⟨Matrix.PosSemidef.one, by simp⟩,
    isQuantumChannel_dropAncilla, isQuantumChannel_dropAncilla, ?_⟩
  rw [eaSimulatedChannel_trivial, diamondNorm_self_sub]
  exact hε.le

/-- The von Neumann entropy of a $1$-dimensional density matrix $(1)$ is `0`. -/
@[category test, AMS 15 81 94]
theorem vonNeumannEntropy_one_dim :
    vonNeumannEntropy (1 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) 1 := by simp
  rw [vonNeumannEntropy, h1, cfc_algebraMap]
  simp [Real.negMulLog]

/-- The von Neumann entropy of the $d$-dimensional maximally mixed state $\frac{1}{d} I_d$ is
$\log_2 d$. -/
@[category API, AMS 15 81 94]
theorem vonNeumannEntropy_maximallyMixed {d : ℕ} (hd : 0 < d) :
    vonNeumannEntropy ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      Real.log d / Real.log 2 := by
  have halg : ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (d : ℝ)⁻¹ := by
    rw [Algebra.algebraMap_eq_smul_one]
  rw [vonNeumannEntropy, halg, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, Real.negMulLog, Real.log_inv]
  field_simp [hd0]

/-- The maximally mixed qubit state $\frac{1}{2} I_2$ has von Neumann entropy $1$ bit. -/
@[category test, AMS 15 81 94]
theorem vonNeumannEntropy_maximallyMixed_two :
    vonNeumannEntropy ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  have h := vonNeumannEntropy_maximallyMixed (d := 2) (by norm_num)
  simp only [Nat.cast_ofNat] at h
  rw [h]
  exact div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))

/-! ### Main theorem and variants -/

/--
**Open Quantum Problem 17 (Reversibility of entanglement-assisted coding).**
For any two finite-dimensional quantum channels $S$ and $T$ with positive entanglement-assisted
classical capacities, is $C_E(T, S) = C_E(S, T)^{-1}$?

**Answer: yes.** Proved by Bennett, Devetak, Harrow, Shor, and Winter [BDHSW14] and independently
by Berta, Christandl, and Renner [BCR11] via the Quantum Reverse Shannon Theorem.
-/
@[category research solved, question, AMS 15 47 81 94]
theorem reversibility_of_entanglement_assisted_coding :
    ∀ (aS bS aT bT : ℕ)
      (S : Matrix (Fin aS) (Fin aS) ℂ →ₗ[ℂ] Matrix (Fin bS) (Fin bS) ℂ)
      (T : Matrix (Fin aT) (Fin aT) ℂ →ₗ[ℂ] Matrix (Fin bT) (Fin bT) ℂ),
      IsQuantumChannel S → IsQuantumChannel T →
      0 < eaClassicalCapacity S → 0 < eaClassicalCapacity T →
      eaInterconversionCapacity T S = (eaInterconversionCapacity S T)⁻¹ := by
  sorry

/--
**Explicit interconversion ratio (BSST + Quantum Reverse Shannon Theorem).**
For any two finite-dimensional quantum channels $S$ and $T$ with positive entanglement-assisted
classical capacities, the asymptotic entanglement-assisted rate for simulating $T$ from $S$ is
$$C_E(T, S) = \frac{C_{EA}(S)}{C_{EA}(T)}.$$
See [BDHSW14, BCR11, BSST02].
-/
@[category research solved, AMS 15 47 81 94]
theorem reversibility_of_entanglement_assisted_coding.variants.ratio_formula :
    ∀ (aS bS aT bT : ℕ)
      (S : Matrix (Fin aS) (Fin aS) ℂ →ₗ[ℂ] Matrix (Fin bS) (Fin bS) ℂ)
      (T : Matrix (Fin aT) (Fin aT) ℂ →ₗ[ℂ] Matrix (Fin bT) (Fin bT) ℂ),
      IsQuantumChannel S → IsQuantumChannel T →
      0 < eaClassicalCapacity S → 0 < eaClassicalCapacity T →
      eaInterconversionCapacity T S = eaClassicalCapacity S / eaClassicalCapacity T := by
  sorry

/--
**Quantum Reverse Shannon Theorem** ([BSST02] conjecture; proved in [BDHSW14, BCR11]).
Every finite-dimensional quantum channel $\Phi$ can be simulated asymptotically in the diamond
norm using shared entanglement and noiseless classical communication at rate $C_{EA}(\Phi)$ bits
per channel use, and no lower rate suffices: $S_E(\Phi) = C_{EA}(\Phi)$.
-/
@[category research solved, AMS 15 47 81 94]
theorem reversibility_of_entanglement_assisted_coding.variants.quantum_reverse_shannon :
    ∀ (a b : ℕ) (Φ : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ),
      0 < a → 0 < b → IsQuantumChannel Φ →
      eaSimulationCost Φ = eaClassicalCapacity Φ := by
  sorry

/--
**Bennett–Shor–Smolin–Thapliyal (BSST) Coding Theorem** [BSST99, BSST02].
The operational entanglement-assisted classical capacity $C_E(\Delta_2, \Phi)$ of a
finite-dimensional quantum channel $\Phi$ equals the single-letter mutual-information maximum
$C_{EA}(\Phi)$.
-/
@[category research solved, AMS 15 47 81 94]
theorem reversibility_of_entanglement_assisted_coding.variants.bsst_coding_theorem :
    ∀ (a b : ℕ) (Φ : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ),
      0 < a → 0 < b → IsQuantumChannel Φ →
      eaInterconversionCapacity classicalBitChannel Φ = eaClassicalCapacity Φ := by
  sorry

/--
**Additivity of entanglement-assisted classical capacity** [BSST02].
For any two finite-dimensional quantum channels $\Phi_1$ and $\Phi_2$,
$$C_{EA}(\Phi_1 \otimes \Phi_2) = C_{EA}(\Phi_1) + C_{EA}(\Phi_2).$$
-/
@[category research solved, AMS 15 47 81 94]
theorem reversibility_of_entanglement_assisted_coding.variants.additivity :
    ∀ (a₁ b₁ a₂ b₂ : ℕ)
      (Φ₁ : Matrix (Fin a₁) (Fin a₁) ℂ →ₗ[ℂ] Matrix (Fin b₁) (Fin b₁) ℂ)
      (Φ₂ : Matrix (Fin a₂) (Fin a₂) ℂ →ₗ[ℂ] Matrix (Fin b₂) (Fin b₂) ℂ),
      0 < a₁ → 0 < b₁ → 0 < a₂ → 0 < b₂ →
      IsQuantumChannel Φ₁ → IsQuantumChannel Φ₂ →
      eaClassicalCapacity (tensorChannel Φ₁ Φ₂) =
        eaClassicalCapacity Φ₁ + eaClassicalCapacity Φ₂ := by
  sorry

/--
**Two-step coding inequality** (noted on the OQP #17 page).
Chaining an entanglement-assisted simulation of $S$ from $R$ with one of $T$ from $S$ yields
$C_E(T, S)\, C_E(S, R) \le C_E(T, R)$, and in particular $C_E(T, S)\, C_E(S, T) \le 1$.
-/
@[category textbook, AMS 15 47 81 94]
theorem reversibility_of_entanglement_assisted_coding.variants.two_step_inequality :
    ∀ (aR bR aS bS aT bT : ℕ)
      (R : Matrix (Fin aR) (Fin aR) ℂ →ₗ[ℂ] Matrix (Fin bR) (Fin bR) ℂ)
      (S : Matrix (Fin aS) (Fin aS) ℂ →ₗ[ℂ] Matrix (Fin bS) (Fin bS) ℂ)
      (T : Matrix (Fin aT) (Fin aT) ℂ →ₗ[ℂ] Matrix (Fin bT) (Fin bT) ℂ),
      IsQuantumChannel R → IsQuantumChannel S → IsQuantumChannel T →
      0 < eaClassicalCapacity R → 0 < eaClassicalCapacity S → 0 < eaClassicalCapacity T →
      eaInterconversionCapacity T S * eaInterconversionCapacity S R ≤
        eaInterconversionCapacity T R := by
  sorry

end OpenQuantumProblem17
