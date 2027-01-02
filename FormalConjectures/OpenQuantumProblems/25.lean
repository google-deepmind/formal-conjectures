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
# Open Quantum Problem 25: Lockable entanglement measures

**Problem:** Are two-way distillable entanglement $D_\leftrightarrow$ and the distillable secret
key rate $K_D$ lockable?

A bipartite entanglement (or correlation) measure $E$ is **lockable** (more precisely,
**AB-lockable**) if discarding a single local qubit held by one of the parties can reduce $E$
by an arbitrarily large amount [HHHO05]:
$$\sup_{\rho_{aA:B},\, \dim(a) = 2} \bigl(E(\rho_{aA:B}) - E(\operatorname{Tr}_a \rho_{aA:B})\bigr)
  = +\infty.$$
Horodecki, Horodecki, Horodecki and Oppenheim [HHHO05] introduced entanglement locking and proved
that entanglement of formation $E_F$, entanglement cost $E_C$, logarithmic negativity $E_N$, and
one-way distillable entanglement $D_\to$ are all lockable, whereas the relative entropy of
entanglement $E_R$ is non-lockable: losing one qubit can reduce $E_R$ by at most $2$. Christandl
and Winter [CW05] subsequently showed that squashed entanglement $E_{\mathrm{sq}}$ is also
lockable.

For the two central operational quantities in the problem:
- **Two-way distillable entanglement** $D_\leftrightarrow(\rho_{AB})$ is the optimal asymptotic
  rate at which maximally entangled pairs can be distilled from $\rho_{AB}^{\otimes n}$ using
  two-way LOCC [BBPSSW96].
- **Distillable secret key rate** $K_D(\rho_{AB})$ is the optimal asymptotic rate at which secret
  key bits — equivalently, private states (pdits) $\gamma_m$ [HHHO09, Theorem 1] — can be
  distilled from $\rho_{AB}^{\otimes n}$ under two-way LOCC.

Christandl, Ekert, Horodecki, Horodecki, Oppenheim and Renner [CEHHOR07] proved that $K_D$ is
not *E-lockable* (giving an extra qubit to the eavesdropper Eve cannot drop $K_D$ arbitrarily),
while leaving the *AB-lockability* question (loss of a local qubit by Alice or Bob) open.
Partial non-lockability results for restricted classes of private states were obtained in
[HSKSY21], and unlocking bounds for pure-state ensembles were analyzed in [Go07], but both parts
of Open Quantum Problem 25 remain open in general.

*References:*
- Open Quantum Problems, Problem 25:
  <https://oqp.iqoqi.oeaw.ac.at/lockable-entanglement-measures>
- Open Quantum Problems list:
  <https://oqp.iqoqi.oeaw.ac.at/open-quantum-problems>
- Formal Conjectures issue #3441:
  <https://github.com/google-deepmind/formal-conjectures/issues/3441>
- [KW05] O. Krüger and R. F. Werner, *Some Open Problems in Quantum Information Theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166) (2005), Problem 25.
- [HHHO05] K. Horodecki, M. Horodecki, P. Horodecki and J. Oppenheim,
  *Locking entanglement measures with a single qubit*,
  Phys. Rev. Lett. 94, 200501 (2005),
  [arXiv:quant-ph/0404096](https://arxiv.org/abs/quant-ph/0404096).
- [CW05] M. Christandl and A. Winter,
  *Uncertainty, monogamy, and locking of quantum correlations*,
  IEEE Trans. Inf. Theory 51, 3159–3165 (2005),
  [arXiv:quant-ph/0501090](https://arxiv.org/abs/quant-ph/0501090).
- [BBPSSW96] C. H. Bennett, G. Brassard, S. Popescu, B. Schumacher, J. A. Smolin and
  W. K. Wootters, *Purification of noisy entanglement and faithful teleportation via noisy
  channels*, Phys. Rev. Lett. 76, 722–725 (1996),
  [arXiv:quant-ph/9511027](https://arxiv.org/abs/quant-ph/9511027).
- [DW05] I. Devetak and A. Winter,
  *Distillation of secret key and entanglement from quantum states*,
  Proc. R. Soc. A 461, 207–235 (2005),
  [arXiv:quant-ph/0306078](https://arxiv.org/abs/quant-ph/0306078).
- [HHHO09] K. Horodecki, M. Horodecki, P. Horodecki and J. Oppenheim,
  *General paradigm for distilling classical key from quantum states*,
  IEEE Trans. Inf. Theory 55, 1898–1929 (2009),
  [arXiv:quant-ph/0506189](https://arxiv.org/abs/quant-ph/0506189).
- [CEHHOR07] M. Christandl, A. Ekert, M. Horodecki, P. Horodecki, J. Oppenheim and R. Renner,
  *Unifying classical and quantum key distillation*, TCC 2007,
  [arXiv:quant-ph/0608199](https://arxiv.org/abs/quant-ph/0608199).
- [Go07] G. Gour, *How many ebits can be unlocked with one classical bit?*,
  Phys. Rev. A 75, 054301 (2007),
  [arXiv:quant-ph/0703246](https://arxiv.org/abs/quant-ph/0703246).
- [HSKSY21] K. Horodecki, M. Studziński, R. P. Kostecki, O. Sakarya and D. Yang,
  *Upper bounds on the leakage of private data and an operational approach to Markovianity*,
  Phys. Rev. A 104, 052422 (2021),
  [arXiv:2107.10737](https://arxiv.org/abs/2107.10737).
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace OpenQuantumProblem25

noncomputable section

section BasicQuantum

variable {A B C : Type*}

/-- A square operator on a finite-dimensional Hilbert space indexed by `I`. -/
abbrev Operator (I : Type*) := Matrix I I ℂ

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix [Fintype A] (ρ : Operator A) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Partial trace over the first subsystem: $\operatorname{Tr}_A(\rho_{AB})$. -/
def partialTraceLeft [Fintype A] (ρ : Operator (A × B)) : Operator B :=
  fun i j => ∑ a, ρ (a, i) (a, j)

/-- Partial trace over the second subsystem: $\operatorname{Tr}_B(\rho_{AB})$. -/
def partialTraceRight [Fintype B] (ρ : Operator (A × B)) : Operator A :=
  fun i j => ∑ b, ρ (i, b) (j, b)

/-- Partial transpose on the second subsystem: $(X \otimes Y)^\Gamma = X \otimes Y^\intercal$. -/
def partialTransposeRight (X : Operator (A × B)) : Operator (A × B) :=
  fun i j => X (i.1, j.2) (j.1, i.2)

/-- A bipartite state is separable if it is a finite convex combination of product states. -/
def IsSeparable [Fintype A] [Fintype B] (ρ : Operator (A × B)) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (α : Fin k → Operator A) (β : Fin k → Operator B),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    (∀ i, IsDensityMatrix (α i)) ∧ (∀ i, IsDensityMatrix (β i)) ∧
    ρ = ∑ i, (p i : ℂ) • (α i ⊗ₖ β i)

/-- The trace norm $\|X\|_1 = \operatorname{Tr}\sqrt{X^\dagger X}$. -/
def traceNorm [Fintype A] [DecidableEq A] (X : Operator A) : ℝ :=
  (cfc (Real.sqrt : ℝ → ℝ) (star X * X)).trace.re

/-- The base-2 von Neumann entropy $S(\rho) = -\operatorname{Tr}(\rho \log_2 \rho)$, where
$0 \log_2 0 = 0$. -/
def vonNeumannEntropy [Fintype A] [DecidableEq A] (ρ : Operator A) : ℝ :=
  -(cfc (fun x : ℝ => x * Real.logb 2 x) ρ).trace.re

/-- The pure state $|\psi\rangle\langle\psi|$ associated with a vector $\psi$. -/
def pureState (ψ : A → ℂ) : Operator A :=
  vecMulVec ψ (star ψ)

/-- The maximally entangled state $|\Phi_m^+\rangle\langle\Phi_m^+|$ on
$\mathbb{C}^m \otimes \mathbb{C}^m$, where $|\Phi_m^+\rangle = \frac{1}{\sqrt{m}}\sum_i |ii\rangle$. -/
def maximallyEntangledState (m : ℕ) : Operator (Fin m × Fin m) :=
  let v : Fin m × Fin m → ℂ := fun p => if p.1 = p.2 then 1 else 0
  ((m : ℂ)⁻¹) • vecMulVec v (star v)

/-- The $n$-fold bipartite tensor power $\rho^{\otimes n}$ on
$\mathbb{C}^{d_A^n} \otimes \mathbb{C}^{d_B^n}$, grouped by party. -/
def bipartiteTensorPow {dA dB : ℕ} (ρ : Operator (Fin dA × Fin dB)) (n : ℕ) :
    Operator (Fin (dA ^ n) × Fin (dB ^ n)) :=
  fun u v => ∏ i : Fin n,
    ρ (finFunctionFinEquiv.symm u.1 i, finFunctionFinEquiv.symm u.2 i)
      (finFunctionFinEquiv.symm v.1 i, finFunctionFinEquiv.symm v.2 i)

/-- Reindex a state on $(\mathbb{C}^2 \otimes \mathbb{C}^{d_A}) \otimes \mathbb{C}^{d_B}$ to
$\mathbb{C}^{2 d_A} \otimes \mathbb{C}^{d_B}$ by grouping the qubit `a` with Alice's register `A`. -/
def reindexAliceQubit {dA dB : ℕ} (ρ : Operator ((Fin 2 × Fin dA) × Fin dB)) :
    Operator (Fin (2 * dA) × Fin dB) :=
  let e : Fin (2 * dA) × Fin dB ≃ (Fin 2 × Fin dA) × Fin dB :=
    finProdFinEquiv.symm.prodCongr (Equiv.refl (Fin dB))
  ρ.submatrix e e

/-- Trace out Alice's extra qubit `a` from a state $\rho_{aA:B}$ to obtain
$\operatorname{Tr}_a(\rho_{aA:B})$ on $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$. -/
def dropAliceQubit {dA dB : ℕ} (ρ : Operator ((Fin 2 × Fin dA) × Fin dB)) :
    Operator (Fin dA × Fin dB) :=
  fun u v => ∑ q : Fin 2, ρ ((q, u.1), u.2) ((q, v.1), v.2)

/-- Single-qubit **AB-lockability** of a bipartite entanglement measure $E$: losing a single local
qubit on Alice's side can reduce $E$ by an arbitrarily large amount [HHHO05]. -/
def IsLockable (E : ∀ {dA dB : ℕ}, Operator (Fin dA × Fin dB) → ℝ) : Prop :=
  ∀ M : ℝ, ∃ (dA dB : ℕ) (ρ : Operator ((Fin 2 × Fin dA) × Fin dB)),
    IsDensityMatrix ρ ∧ E (reindexAliceQubit ρ) - E (dropAliceQubit ρ) > M

end BasicQuantum

section ChannelsAndLOCC

variable {A B A' B' : Type*}

/-- The Choi matrix $\sum_{i,j} |i\rangle\langle j| \otimes \Phi(|i\rangle\langle j|)$ of a linear
map $\Phi$. -/
def choiMatrix [DecidableEq A] (Φ : Operator A →ₗ[ℂ] Operator B) : Operator (A × B) :=
  fun i j => Φ (Matrix.single i.1 j.1 1) i.2 j.2

/-- Complete positivity via Choi's theorem. -/
def IsCompletelyPositive [DecidableEq A] (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  (choiMatrix Φ).PosSemidef

/-- Trace preservation: $\operatorname{Tr}(\Phi(X)) = \operatorname{Tr}(X)$ for all $X$. -/
def IsTracePreserving [Fintype A] [Fintype B] (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  ∀ X, (Φ X).trace = X.trace

/-- A quantum channel is a completely positive trace-preserving (CPTP) linear map. -/
def IsQuantumChannel [Fintype A] [Fintype B] [DecidableEq A]
    (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  IsCompletelyPositive Φ ∧ IsTracePreserving Φ

/-- A finite quantum instrument is a family of completely positive maps whose sum is trace
preserving. -/
def IsQuantumInstrument [Fintype A] [Fintype B] [DecidableEq A] {k : ℕ}
    (ℰ : Fin k → (Operator A →ₗ[ℂ] Operator B)) : Prop :=
  (∀ i, IsCompletelyPositive (ℰ i)) ∧ IsTracePreserving (∑ i, ℰ i)

/-- Tensor product $\Phi \otimes \Psi$ of two linear superoperators on matrix algebras, determined
by $(\Phi \otimes \Psi)(X \otimes Y) = \Phi(X) \otimes \Psi(Y)$. -/
def tensorLinearMap [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Φ : Operator A →ₗ[ℂ] Operator A') (Ψ : Operator B →ₗ[ℂ] Operator B') :
    Operator (A × B) →ₗ[ℂ] Operator (A' × B') where
  toFun X := fun u v =>
    ∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
      X (a₁, b₁) (a₂, b₂) * Φ (Matrix.single a₁ a₂ 1) u.1 v.1 * Ψ (Matrix.single b₁ b₂ 1) u.2 v.2
  map_add' X Y := by
    ext u v
    change (∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
        (X (a₁, b₁) (a₂, b₂) + Y (a₁, b₁) (a₂, b₂)) *
          Φ (Matrix.single a₁ a₂ 1) u.1 v.1 * Ψ (Matrix.single b₁ b₂ 1) u.2 v.2) =
      (∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
        X (a₁, b₁) (a₂, b₂) * Φ (Matrix.single a₁ a₂ 1) u.1 v.1 * Ψ (Matrix.single b₁ b₂ 1) u.2 v.2) +
      (∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
        Y (a₁, b₁) (a₂, b₂) * Φ (Matrix.single a₁ a₂ 1) u.1 v.1 * Ψ (Matrix.single b₁ b₂ 1) u.2 v.2)
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext u v
    change (∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
        (c * X (a₁, b₁) (a₂, b₂)) *
          Φ (Matrix.single a₁ a₂ 1) u.1 v.1 * Ψ (Matrix.single b₁ b₂ 1) u.2 v.2) =
      c * (∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
        X (a₁, b₁) (a₂, b₂) * Φ (Matrix.single a₁ a₂ 1) u.1 v.1 * Ψ (Matrix.single b₁ b₂ 1) u.2 v.2)
    simp only [mul_assoc, Finset.mul_sum]

/-- A bipartite channel is **one-way LOCC** (from Alice to Bob) if Alice performs a quantum
instrument $\{\mathcal{E}_i\}$ and communicates the classical outcome $i$ to Bob, who applies a
conditional quantum channel $\mathcal{F}_i$. -/
def IsOneWayLOCC {dA dB dA' dB' : ℕ}
    (Λ : Operator (Fin dA × Fin dB) →ₗ[ℂ] Operator (Fin dA' × Fin dB')) : Prop :=
  ∃ (k : ℕ)
    (ℰ : Fin k → (Operator (Fin dA) →ₗ[ℂ] Operator (Fin dA')))
    (ℱ : Fin k → (Operator (Fin dB) →ₗ[ℂ] Operator (Fin dB'))),
    IsQuantumInstrument ℰ ∧ (∀ i, IsQuantumChannel (ℱ i)) ∧
      Λ = ∑ i, tensorLinearMap (ℰ i) (ℱ i)

/-- Finite-round **two-way LOCC** channels, defined inductively by alternating local quantum
instruments with classical communication of the outcome:
- `localChannels`: a product of local quantum channels $\Phi \otimes \Psi$ (0 rounds).
- `aliceRound`: Alice applies an instrument $\{\mathcal{E}_i\}$ and sends outcome $i$ to Bob,
  followed conditionally by a finite-round LOCC channel $\Lambda_i$.
- `bobRound`: Bob applies an instrument $\{\mathcal{F}_i\}$ and sends outcome $i$ to Alice,
  followed conditionally by a finite-round LOCC channel $\Lambda_i$. -/
inductive IsLOCC : ∀ {dA dB dA' dB' : ℕ},
    (Operator (Fin dA × Fin dB) →ₗ[ℂ] Operator (Fin dA' × Fin dB')) → Prop
  | localChannels {dA dB dA' dB' : ℕ}
      (Φ : Operator (Fin dA) →ₗ[ℂ] Operator (Fin dA'))
      (Ψ : Operator (Fin dB) →ₗ[ℂ] Operator (Fin dB'))
      (hΦ : IsQuantumChannel Φ) (hΨ : IsQuantumChannel Ψ) :
      IsLOCC (tensorLinearMap Φ Ψ)
  | aliceRound {dA dA₁ dB dA' dB' k : ℕ}
      (ℰ : Fin k → (Operator (Fin dA) →ₗ[ℂ] Operator (Fin dA₁)))
      (Λ : Fin k → (Operator (Fin dA₁ × Fin dB) →ₗ[ℂ] Operator (Fin dA' × Fin dB')))
      (hℰ : IsQuantumInstrument ℰ)
      (hΛ : ∀ i, IsLOCC (Λ i)) :
      IsLOCC (∑ i, (Λ i).comp (tensorLinearMap (ℰ i) LinearMap.id))
  | bobRound {dA dB dB₁ dA' dB' k : ℕ}
      (ℱ : Fin k → (Operator (Fin dB) →ₗ[ℂ] Operator (Fin dB₁)))
      (Λ : Fin k → (Operator (Fin dA × Fin dB₁) →ₗ[ℂ] Operator (Fin dA' × Fin dB')))
      (hℱ : IsQuantumInstrument ℱ)
      (hΛ : ∀ i, IsLOCC (Λ i)) :
      IsLOCC (∑ i, (Λ i).comp (tensorLinearMap LinearMap.id (ℱ i)))

end ChannelsAndLOCC

section EntanglementMeasures

/-- A rate $R \ge 0$ is achievable for **two-way entanglement distillation** from $\rho$ if for
every $\varepsilon > 0$ and all sufficiently large $n$, there exist $m \ge 1$ with
$\frac{\log_2 m}{n} \ge R - \varepsilon$ and a two-way LOCC channel $\Lambda$ mapping
$\rho^{\otimes n}$ within trace distance $\varepsilon$ of $\Phi_m^+$ [BBPSSW96]. -/
def IsAchievableDistillRate {dA dB : ℕ} (ρ : Operator (Fin dA × Fin dB)) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
    ∃ (m : ℕ) (Λ : Operator (Fin (dA ^ n) × Fin (dB ^ n)) →ₗ[ℂ] Operator (Fin m × Fin m)),
      0 < m ∧ Real.logb 2 m / n ≥ R - ε ∧ IsLOCC Λ ∧
        traceNorm (Λ (bipartiteTensorPow ρ n) - maximallyEntangledState m) ≤ ε

/-- **Two-way distillable entanglement** $D_\leftrightarrow(\rho)$: the supremum of achievable
two-way LOCC entanglement distillation rates. -/
def distillableEntanglement {dA dB : ℕ} (ρ : Operator (Fin dA × Fin dB)) : ℝ :=
  sSup {R : ℝ | IsAchievableDistillRate ρ R}

/-- A rate $R \ge 0$ is achievable for **one-way entanglement distillation** (Alice to Bob) from
$\rho$ [HHHO05, DW05]. -/
def IsAchievableOneWayDistillRate {dA dB : ℕ} (ρ : Operator (Fin dA × Fin dB)) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
    ∃ (m : ℕ) (Λ : Operator (Fin (dA ^ n) × Fin (dB ^ n)) →ₗ[ℂ] Operator (Fin m × Fin m)),
      0 < m ∧ Real.logb 2 m / n ≥ R - ε ∧ IsOneWayLOCC Λ ∧
        traceNorm (Λ (bipartiteTensorPow ρ n) - maximallyEntangledState m) ≤ ε

/-- **One-way distillable entanglement** $D_\to(\rho)$: the supremum of achievable one-way LOCC
entanglement distillation rates. -/
def oneWayDistillableEntanglement {dA dB : ℕ} (ρ : Operator (Fin dA × Fin dB)) : ℝ :=
  sSup {R : ℝ | IsAchievableOneWayDistillRate ρ R}

/-- The block-diagonal **twisting unitary**
$U = \sum_{i, j \in \mathrm{Fin}\, m} |ij\rangle\langle ij|_{AB} \otimes U_{ij}$
acting on $(A \times A') \times (B \times B')$, where each $U_{ij}$ acts on the shield
$A' \times B'$ [HHHO09]. -/
def twistingMatrix {m dA' dB' : ℕ}
    (U : Fin m → Fin m → Operator (Fin dA' × Fin dB')) :
    Operator ((Fin m × Fin dA') × (Fin m × Fin dB')) :=
  fun x y =>
    if x.1.1 = y.1.1 ∧ x.2.1 = y.2.1 then
      U x.1.1 x.2.1 (x.1.2, x.2.2) (y.1.2, y.2.2)
    else 0

/-- Embed $\Phi_m^+ \otimes \sigma_{A'B'}$ into the party-grouped space
$(A \times A') \times (B \times B')$. -/
def untwistedPrivateState {m dA' dB' : ℕ} (σ : Operator (Fin dA' × Fin dB')) :
    Operator ((Fin m × Fin dA') × (Fin m × Fin dB')) :=
  fun x y => maximallyEntangledState m (x.1.1, x.2.1) (y.1.1, y.2.1) *
    σ (x.1.2, x.2.2) (y.1.2, y.2.2)

/-- Reindex a private state from $(A \times A') \times (B \times B')$ to
$\mathbb{C}^{m d_{A'}} \otimes \mathbb{C}^{m d_{B'}}$. -/
def reindexPrivateState {m dA' dB' : ℕ}
    (γ : Operator ((Fin m × Fin dA') × (Fin m × Fin dB'))) :
    Operator (Fin (m * dA') × Fin (m * dB')) :=
  let e : Fin (m * dA') × Fin (m * dB') ≃ (Fin m × Fin dA') × (Fin m × Fin dB') :=
    finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm
  γ.submatrix e e

/-- A **private state** (pdit) $\gamma$ of key dimension $m$ with shield dimensions $(d_{A'}, d_{B'})$
is a state of the form $U (\Phi_m^+ \otimes \sigma_{A'B'}) U^\dagger$, where $\sigma_{A'B'}$ is a
density matrix on the shield and $U$ is a twisting unitary [HHHO09, eq. (14)]. -/
def IsPrivateState (m dA' dB' : ℕ) (γ : Operator (Fin (m * dA') × Fin (m * dB'))) : Prop :=
  ∃ (σ : Operator (Fin dA' × Fin dB'))
    (U : Fin m → Fin m → Operator (Fin dA' × Fin dB')),
    IsDensityMatrix σ ∧
    (∀ i j, U i j ∈ Matrix.unitaryGroup (Fin dA' × Fin dB') ℂ) ∧
    γ = reindexPrivateState (twistingMatrix U * untwistedPrivateState σ * star (twistingMatrix U))

/-- A rate $R \ge 0$ is achievable for **secret key distillation** from $\rho$ if Alice and Bob can
distill private states $\gamma_m$ of key dimension $m$ with $\frac{\log_2 m}{n} \ge R - \varepsilon$
within trace distance $\varepsilon$ using two-way LOCC. By [HHHO09, Theorem 1], this is equivalent
to distilling secret key bits secure against an adversary holding a purification of $\rho$. -/
def IsAchievableKeyRate {dA dB : ℕ} (ρ : Operator (Fin dA × Fin dB)) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
    ∃ (m dA' dB' : ℕ)
      (γ : Operator (Fin (m * dA') × Fin (m * dB')))
      (Λ : Operator (Fin (dA ^ n) × Fin (dB ^ n)) →ₗ[ℂ]
        Operator (Fin (m * dA') × Fin (m * dB'))),
      0 < m ∧ 0 < dA' ∧ 0 < dB' ∧ Real.logb 2 m / n ≥ R - ε ∧
        IsPrivateState m dA' dB' γ ∧ IsLOCC Λ ∧
        traceNorm (Λ (bipartiteTensorPow ρ n) - γ) ≤ ε

/-- **Distillable secret key rate** $K_D(\rho)$: the supremum of achievable secret key distillation
rates under two-way LOCC [HHHO09]. -/
def distillableKey {dA dB : ℕ} (ρ : Operator (Fin dA × Fin dB)) : ℝ :=
  sSup {R : ℝ | IsAchievableKeyRate ρ R}

/-- **Logarithmic negativity** $E_N(\rho) = \log_2 \|\rho^\Gamma\|_1$. -/
def logarithmicNegativity {dA dB : ℕ} (ρ : Operator (Fin dA × Fin dB)) : ℝ :=
  Real.logb 2 (traceNorm (partialTransposeRight ρ))

/-- **Entanglement of formation**
$E_F(\rho) = \inf \left\{\sum_i p_i S(\operatorname{Tr}_B |\psi_i\rangle\langle\psi_i|) :
\rho = \sum_i p_i |\psi_i\rangle\langle\psi_i|\right\}$,
the convex roof of the reduced von Neumann entropy over pure-state decompositions of $\rho$. -/
def entanglementOfFormation {dA dB : ℕ} (ρ : Operator (Fin dA × Fin dB)) : ℝ :=
  sInf {v : ℝ | ∃ (k : ℕ) (p : Fin k → ℝ) (ψ : Fin k → Fin dA × Fin dB → ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    (∀ i, ∑ x, ‖ψ i x‖ ^ 2 = 1) ∧
    ρ = ∑ i, (p i : ℂ) • pureState (ψ i) ∧
    v = ∑ i, p i * vonNeumannEntropy (partialTraceRight (pureState (ψ i)))}

/-- **Entanglement cost** $E_C(\rho) = \inf_{n \ge 1} \frac{1}{n} E_F(\rho^{\otimes n})$, equal to
the regularized entanglement of formation $\lim_{n \to \infty} \frac{1}{n} E_F(\rho^{\otimes n})$
by subadditivity of $E_F$. -/
def entanglementCost {dA dB : ℕ} (ρ : Operator (Fin dA × Fin dB)) : ℝ :=
  sInf {v : ℝ | ∃ n : ℕ, 0 < n ∧ v = entanglementOfFormation (bipartiteTensorPow ρ n) / n}

/-- **Quantum relative entropy** $S(\rho \| \sigma) = \operatorname{Tr}(\rho \log_2 \rho) -
\operatorname{Tr}(\rho \log_2 \sigma)$ in base 2, used for positive definite $\sigma$. -/
def quantumRelativeEntropy {I : Type*} [Fintype I] [DecidableEq I]
    (ρ σ : Operator I) : ℝ :=
  -vonNeumannEntropy ρ - (ρ * cfc (Real.logb 2) σ).trace.re

/-- **Relative entropy of entanglement**
$E_R(\rho) = \inf_{\sigma \in \mathrm{Sep},\, \sigma > 0} S(\rho \| \sigma)$.
Restricting to positive definite separable states gives the same infimum by convexity and
continuity along $(1 - \varepsilon)\sigma + \varepsilon I / (d_A d_B)$. -/
def relativeEntropyOfEntanglement {dA dB : ℕ} (ρ : Operator (Fin dA × Fin dB)) : ℝ :=
  sInf {v : ℝ | ∃ σ : Operator (Fin dA × Fin dB),
    IsSeparable σ ∧ σ.PosDef ∧ v = quantumRelativeEntropy ρ σ}

/-- The $AE$ marginal of a tripartite state $\rho_{ABE}$ on $(A \times B) \times E$. -/
def marginalAE {dA dB dE : ℕ} (ρ : Operator ((Fin dA × Fin dB) × Fin dE)) :
    Operator (Fin dA × Fin dE) :=
  fun x y => ∑ b : Fin dB, ρ ((x.1, b), x.2) ((y.1, b), y.2)

/-- The $BE$ marginal of a tripartite state $\rho_{ABE}$ on $(A \times B) \times E$. -/
def marginalBE {dA dB dE : ℕ} (ρ : Operator ((Fin dA × Fin dB) × Fin dE)) :
    Operator (Fin dB × Fin dE) :=
  fun x y => ∑ a : Fin dA, ρ ((a, x.1), x.2) ((a, y.1), y.2)

/-- Quantum conditional mutual information
$I(A; B | E)_\rho = S(\rho_{AE}) + S(\rho_{BE}) - S(\rho_E) - S(\rho_{ABE})$. -/
def conditionalMutualInformation {dA dB dE : ℕ}
    (ρ : Operator ((Fin dA × Fin dB) × Fin dE)) : ℝ :=
  vonNeumannEntropy (marginalAE ρ) + vonNeumannEntropy (marginalBE ρ) -
    vonNeumannEntropy (partialTraceLeft ρ) - vonNeumannEntropy ρ

/-- **Squashed entanglement**
$E_{\mathrm{sq}}(\rho_{AB}) = \frac{1}{2} \inf_{\rho_{ABE}} I(A; B | E)_\rho$,
where the infimum runs over all finite-dimensional extensions $\rho_{ABE}$ satisfying
$\operatorname{Tr}_E(\rho_{ABE}) = \rho_{AB}$ [CW05]. -/
def squashedEntanglement {dA dB : ℕ} (ρ : Operator (Fin dA × Fin dB)) : ℝ :=
  (1 / 2 : ℝ) * sInf {v : ℝ | ∃ (dE : ℕ) (τ : Operator ((Fin dA × Fin dB) × Fin dE)),
    0 < dE ∧ IsDensityMatrix τ ∧ partialTraceRight τ = ρ ∧
      v = conditionalMutualInformation τ}

end EntanglementMeasures

section APILemmas

/-- Partial transposition on the second factor is an involution. -/
@[category API, AMS 15 81]
theorem partialTransposeRight_involutive {A B : Type*} :
    Function.Involutive (@partialTransposeRight A B) :=
  fun _ => rfl

/-- Partial trace over the left factor of a product state recovers the right factor. -/
@[category test, AMS 15 81]
theorem partialTraceLeft_kronecker {A B : Type*} [Fintype A]
    {α : Operator A} {β : Operator B} (hα : α.trace = 1) :
    partialTraceLeft (α ⊗ₖ β) = β := by
  ext i j
  simp [partialTraceLeft, ← Finset.sum_mul, Matrix.trace, Matrix.diag] at hα ⊢
  rw [hα, one_mul]

/-- Partial trace over the right factor of a product state recovers the left factor. -/
@[category test, AMS 15 81]
theorem partialTraceRight_kronecker {A B : Type*} [Fintype B]
    {α : Operator A} {β : Operator B} (hβ : β.trace = 1) :
    partialTraceRight (α ⊗ₖ β) = α := by
  ext i j
  simp [partialTraceRight, ← Finset.mul_sum, Matrix.trace, Matrix.diag] at hβ ⊢
  rw [hβ, mul_one]

/-- A product of density matrices is separable. -/
@[category test, AMS 15 81]
theorem isSeparable_kronecker {A B : Type*} [Fintype A] [Fintype B]
    {α : Operator A} {β : Operator B} (hα : IsDensityMatrix α) (hβ : IsDensityMatrix β) :
    IsSeparable (α ⊗ₖ β) :=
  ⟨1, fun _ => 1, fun _ => α, fun _ => β, fun _ => zero_le_one, by simp, fun _ => hα,
    fun _ => hβ, by simp⟩

/-- Every separable state is a density matrix. -/
@[category API, AMS 15 81]
theorem IsSeparable.isDensityMatrix {A B : Type*} [Fintype A] [Fintype B]
    {ρ : Operator (A × B)} (h : IsSeparable ρ) : IsDensityMatrix ρ := by
  obtain ⟨k, p, α, β, hp, hsum, hα, hβ, rfl⟩ := h
  refine ⟨Matrix.posSemidef_sum _ fun i _ =>
      ((hα i).1.kronecker (hβ i).1).smul (Complex.zero_le_real.mpr (hp i)), ?_⟩
  simpa [trace_sum, trace_smul, trace_kronecker, (hα _).2, (hβ _).2] using
    congrArg Complex.ofReal hsum

/-- Every separable state has positive semidefinite partial transpose. -/
@[category API, AMS 15 81]
theorem IsSeparable.partialTransposeRight_posSemidef {A B : Type*} [Fintype A] [Fintype B]
    {ρ : Operator (A × B)} (h : IsSeparable ρ) : (partialTransposeRight ρ).PosSemidef := by
  obtain ⟨k, p, α, β, hp, -, hα, hβ, rfl⟩ := h
  have hpt : partialTransposeRight (∑ i, (p i : ℂ) • (α i ⊗ₖ β i)) =
      ∑ i, (p i : ℂ) • (α i ⊗ₖ (β i)ᵀ) := by
    ext x y
    simp [partialTransposeRight, Matrix.sum_apply]
  rw [hpt]
  exact Matrix.posSemidef_sum _ fun i _ =>
    ((hα i).1.kronecker (hβ i).1.transpose).smul (Complex.zero_le_real.mpr (hp i))

/-- Reindexing Alice's qubit preserves density matrices. -/
@[category API, AMS 15 81]
theorem isDensityMatrix_reindexAliceQubit {dA dB : ℕ}
    {ρ : Operator ((Fin 2 × Fin dA) × Fin dB)} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (reindexAliceQubit ρ) := by
  refine ⟨hρ.1.submatrix _, ?_⟩
  let e : Fin (2 * dA) × Fin dB ≃ (Fin 2 × Fin dA) × Fin dB :=
    finProdFinEquiv.symm.prodCongr (Equiv.refl (Fin dB))
  change (∑ i, ρ (e i) (e i)) = 1
  rw [e.sum_comp (fun x => ρ x x)]
  exact hρ.2

/-- Tracing out Alice's extra qubit preserves density matrices. -/
@[category API, AMS 15 81]
theorem isDensityMatrix_dropAliceQubit {dA dB : ℕ}
    {ρ : Operator ((Fin 2 × Fin dA) × Fin dB)} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (dropAliceQubit ρ) := by
  constructor
  · have hsum : dropAliceQubit ρ = ∑ q : Fin 2,
        ρ.submatrix (fun u : Fin dA × Fin dB => ((q, u.1), u.2))
          (fun u : Fin dA × Fin dB => ((q, u.1), u.2)) := by
      ext u v
      simp [dropAliceQubit, Matrix.sum_apply]
    rw [hsum]
    exact Matrix.posSemidef_sum _ fun q _ => hρ.1.submatrix _
  · change (∑ u : Fin dA × Fin dB, ∑ q : Fin 2, ρ ((q, u.1), u.2) ((q, u.1), u.2)) = 1
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    have htr : ∑ x : Fin 2 × Fin dA × Fin dB, ρ ((x.1, x.2.1), x.2.2) ((x.1, x.2.1), x.2.2) =
        ∑ y : (Fin 2 × Fin dA) × Fin dB, ρ y y :=
      Fintype.sum_equiv (Equiv.prodAssoc (Fin 2) (Fin dA) (Fin dB)).symm _ _ fun _ => rfl
    rw [htr]
    exact hρ.2

/-- The identity map on `Operator A` is a quantum channel. -/
@[category API, AMS 15 47 81]
theorem isQuantumChannel_id {A : Type*} [Fintype A] [DecidableEq A] :
    IsQuantumChannel (LinearMap.id : Operator A →ₗ[ℂ] Operator A) := by
  refine ⟨?_, fun _ => rfl⟩
  let v : A × A → ℂ := fun p => if p.1 = p.2 then 1 else 0
  have hchoi : choiMatrix (LinearMap.id : Operator A →ₗ[ℂ] Operator A) = vecMulVec v (star v) := by
    ext i j
    simp [choiMatrix, vecMulVec, Matrix.single, v]
    aesop
  rw [IsCompletelyPositive, hchoi]
  exact posSemidef_vecMulVec_self_star v

/-- Action of `tensorLinearMap` on a Kronecker product is the Kronecker product of the actions. -/
@[category test, AMS 15 47 81]
theorem tensorLinearMap_kronecker {A B A' B' : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Φ : Operator A →ₗ[ℂ] Operator A') (Ψ : Operator B →ₗ[ℂ] Operator B')
    (X : Operator A) (Y : Operator B) :
    tensorLinearMap Φ Ψ (X ⊗ₖ Y) = Φ X ⊗ₖ Ψ Y := by
  have hX : X = ∑ a₁, ∑ a₂, X a₁ a₂ • Matrix.single a₁ a₂ (1 : ℂ) := by
    simpa [Matrix.smul_single] using matrix_eq_sum_single X
  have hY : Y = ∑ b₁, ∑ b₂, Y b₁ b₂ • Matrix.single b₁ b₂ (1 : ℂ) := by
    simpa [Matrix.smul_single] using matrix_eq_sum_single Y
  ext u v
  change (∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
      (X a₁ a₂ * Y b₁ b₂) * Φ (Matrix.single a₁ a₂ 1) u.1 v.1 * Ψ (Matrix.single b₁ b₂ 1) u.2 v.2) =
    Φ X u.1 v.1 * Ψ Y u.2 v.2
  have hΦ : Φ X u.1 v.1 = ∑ a₁ : A, ∑ a₂ : A, X a₁ a₂ * Φ (Matrix.single a₁ a₂ 1) u.1 v.1 := by
    conv_lhs => rw [hX]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hΨ : Ψ Y u.2 v.2 = ∑ b₁ : B, ∑ b₂ : B, Y b₁ b₂ * Ψ (Matrix.single b₁ b₂ 1) u.2 v.2 := by
    conv_lhs => rw [hY]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hΦ, hΨ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  ring

/-- `tensorLinearMap` is functorial in its first argument when the second argument is `id`. -/
@[category API, AMS 15 47 81]
theorem tensorLinearMap_id_comp {A B A' B' : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [DecidableEq A] [DecidableEq B] [DecidableEq A']
    (ℰ : Operator A →ₗ[ℂ] Operator A') (ℱ : Operator B →ₗ[ℂ] Operator B') :
    (tensorLinearMap LinearMap.id ℱ).comp (tensorLinearMap ℰ LinearMap.id) =
      tensorLinearMap ℰ ℱ := by
  ext X u v
  change (tensorLinearMap LinearMap.id ℱ) (tensorLinearMap ℰ LinearMap.id X) u v =
    tensorLinearMap ℰ ℱ X u v
  have hX : X = ∑ p : A × B, ∑ q : A × B, X p q • Matrix.single p q (1 : ℂ) := by
    simpa [Matrix.smul_single] using matrix_eq_sum_single X
  conv_lhs => rw [hX]
  conv_rhs => rw [hX]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hsingle : Matrix.single p q (1 : ℂ) =
      Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ) := by
    simp [Matrix.single_kronecker_single]
  rw [hsingle, tensorLinearMap_kronecker, LinearMap.id_apply, tensorLinearMap_kronecker,
    LinearMap.id_apply, tensorLinearMap_kronecker]

/-- Every one-way LOCC channel is a finite-round two-way LOCC channel. -/
@[category API, AMS 15 47 81 94]
theorem IsOneWayLOCC.isLOCC {dA dB dA' dB' : ℕ}
    {Λ : Operator (Fin dA × Fin dB) →ₗ[ℂ] Operator (Fin dA' × Fin dB')}
    (h : IsOneWayLOCC Λ) : IsLOCC Λ := by
  obtain ⟨k, ℰ, ℱ, hℰ, hℱ, rfl⟩ := h
  have hrewrite :
      (∑ i, tensorLinearMap (ℰ i) (ℱ i)) =
        ∑ i, (tensorLinearMap LinearMap.id (ℱ i)).comp (tensorLinearMap (ℰ i) LinearMap.id) := by
    refine Finset.sum_congr rfl fun i _ => (tensorLinearMap_id_comp (ℰ i) (ℱ i)).symm
  rw [hrewrite]
  exact IsLOCC.aliceRound ℰ (fun i => tensorLinearMap LinearMap.id (ℱ i)) hℰ fun i =>
    IsLOCC.localChannels LinearMap.id (ℱ i) isQuantumChannel_id (hℱ i)

/-- The maximally entangled state $\Phi_m^+$ is a density matrix for $m > 0$. -/
@[category test, AMS 15 81]
theorem isDensityMatrix_maximallyEntangledState {m : ℕ} (hm : 0 < m) :
    IsDensityMatrix (maximallyEntangledState m) := by
  constructor
  · have hm0 : (0 : ℂ) ≤ ((m : ℂ)⁻¹) := by simp
    exact (posSemidef_vecMulVec_self_star _).smul hm0
  · have hne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    simp [maximallyEntangledState, Matrix.trace, Matrix.diag, vecMulVec, Fintype.sum_prod_type, hne]

/-- The pure state of a unit vector is a density matrix. -/
@[category API, AMS 15 81]
theorem isDensityMatrix_pureState {A : Type*} [Fintype A] {ψ : A → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : IsDensityMatrix (pureState ψ) := by
  refine ⟨posSemidef_vecMulVec_self_star ψ, ?_⟩
  have htr : (pureState ψ).trace = ∑ x, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [pureState, Matrix.trace, Matrix.diag, vecMulVec, Matrix.of_apply, Pi.star_apply,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [htr, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]

/-- The trace norm of the zero matrix is `0`. -/
@[category test, AMS 15 47]
theorem traceNorm_zero {A : Type*} [Fintype A] [DecidableEq A] :
    traceNorm (0 : Operator A) = 0 := by
  simp [traceNorm]

/-- The trace norm of `X - X` is `0`. -/
@[category test, AMS 15 47]
theorem traceNorm_sub_self {A : Type*} [Fintype A] [DecidableEq A] (X : Operator A) :
    traceNorm (X - X) = 0 := by
  simp [traceNorm_zero]

/-- For a one-dimensional shield ($d_{A'} = d_{B'} = 1$) and trivial twisting, $\Phi_m^+$ is a
private state of key dimension $m$. -/
@[category API, AMS 15 81 94]
theorem isPrivateState_maximallyEntangledState (m : ℕ) :
    IsPrivateState m 1 1
      (Matrix.submatrix (maximallyEntangledState m)
        (fun p : Fin (m * 1) × Fin (m * 1) => (Fin.cast (mul_one m) p.1, Fin.cast (mul_one m) p.2))
        (fun p : Fin (m * 1) × Fin (m * 1) => (Fin.cast (mul_one m) p.1, Fin.cast (mul_one m) p.2))) := by
  refine ⟨1, fun _ _ => 1, ?_, fun _ _ => one_mem _, ?_⟩
  · refine ⟨Matrix.PosSemidef.one, ?_⟩
    simp [Matrix.trace, Matrix.diag]
  · have htwist : twistingMatrix (fun (_ _ : Fin m) => (1 : Operator (Fin 1 × Fin 1))) = 1 := by
      ext ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ ⟨⟨c, c'⟩, ⟨d, d'⟩⟩
      have ha' : a' = 0 := Subsingleton.elim a' 0
      have hb' : b' = 0 := Subsingleton.elim b' 0
      have hc' : c' = 0 := Subsingleton.elim c' 0
      have hd' : d' = 0 := Subsingleton.elim d' 0
      subst ha' hb' hc' hd'
      by_cases h : a = c ∧ b = d
      · rcases h with ⟨rfl, rfl⟩
        simp [twistingMatrix]
      · simp [twistingMatrix, h]
    rw [htwist, Matrix.one_mul, star_one, Matrix.mul_one]
    ext ⟨i, j⟩ ⟨k, l⟩
    have hdiv : ∀ x : Fin (m * 1), x.divNat = Fin.cast (mul_one m) x := fun x => by
      ext; simp [Fin.divNat]
    have h1 : ∀ a b : Fin 1 × Fin 1, (1 : Operator (Fin 1 × Fin 1)) a b = 1 := fun a b => by
      rw [Subsingleton.elim a b]; simp
    simp only [Matrix.submatrix_apply, reindexPrivateState, Equiv.prodCongr_apply,
      Prod.map_apply, untwistedPrivateState, finProdFinEquiv_symm_apply, hdiv, h1, mul_one]

/-- Every achievable one-way distillation rate is achievable by two-way LOCC. -/
@[category API, AMS 15 47 81 94]
theorem IsAchievableOneWayDistillRate.toTwoWay {dA dB : ℕ}
    {ρ : Operator (Fin dA × Fin dB)} {R : ℝ} (h : IsAchievableOneWayDistillRate ρ R) :
    IsAchievableDistillRate ρ R := by
  refine ⟨h.1, fun ε hε => ?_⟩
  obtain ⟨N₀, hN⟩ := h.2 ε hε
  refine ⟨N₀, fun n hn hpos => ?_⟩
  obtain ⟨m, Λ, hm, hrate, h1w, herr⟩ := hN n hn hpos
  exact ⟨m, Λ, hm, hrate, h1w.isLOCC, herr⟩

/-- Every achievable two-way entanglement distillation rate is an achievable secret key rate. -/
@[category API, AMS 15 47 81 94]
theorem IsAchievableDistillRate.toKeyRate {dA dB : ℕ}
    {ρ : Operator (Fin dA × Fin dB)} {R : ℝ} (h : IsAchievableDistillRate ρ R) :
    IsAchievableKeyRate ρ R := by
  refine ⟨h.1, fun ε hε => ?_⟩
  obtain ⟨N₀, hN⟩ := h.2 ε hε
  refine ⟨N₀, fun n hn hpos => ?_⟩
  obtain ⟨m, Λ, hm, hrate, hlocc, herr⟩ := hN n hn hpos
  have haux : ∀ (m' : ℕ) (heq : m' = m),
      ∃ (γ : Operator (Fin m' × Fin m'))
        (Λ' : Operator (Fin (dA ^ n) × Fin (dB ^ n)) →ₗ[ℂ] Operator (Fin m' × Fin m')),
        γ = Matrix.submatrix (maximallyEntangledState m)
          (fun p => (Fin.cast heq p.1, Fin.cast heq p.2))
          (fun p => (Fin.cast heq p.1, Fin.cast heq p.2)) ∧
        IsLOCC Λ' ∧ traceNorm (Λ' (bipartiteTensorPow ρ n) - γ) ≤ ε := by
    rintro _ rfl
    exact ⟨maximallyEntangledState _, Λ, rfl, hlocc, herr⟩
  obtain ⟨γ, Λ', hγ, hlocc', herr'⟩ := haux (m * 1) (mul_one m)
  refine ⟨m, 1, 1, γ, Λ', hm, Nat.zero_lt_one, Nat.zero_lt_one, hrate, ?_, hlocc', herr'⟩
  rw [hγ]
  exact isPrivateState_maximallyEntangledState m

/-- The trace-and-prepare channel mapping `X ↦ Tr(X) • 1` on a 1-dimensional output space is a
quantum channel. -/
@[category API, AMS 15 47 81]
theorem isQuantumChannel_tracePrepare {A : Type*} [Fintype A] [DecidableEq A] :
    IsQuantumChannel
      ({ toFun := fun X => X.trace • (1 : Operator (Fin 1))
         map_add' := fun X Y => by simp [Matrix.trace_add, add_smul]
         map_smul' := fun c X => by simp [Matrix.trace_smul, mul_smul] } :
        Operator A →ₗ[ℂ] Operator (Fin 1)) := by
  refine ⟨?_, fun X => by simp [Matrix.trace, Matrix.diag]⟩
  have hchoi : choiMatrix
      ({ toFun := fun X => X.trace • (1 : Operator (Fin 1))
         map_add' := fun X Y => by simp [Matrix.trace_add, add_smul]
         map_smul' := fun c X => by simp [Matrix.trace_smul, mul_smul] } :
        Operator A →ₗ[ℂ] Operator (Fin 1)) = 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hb : b₁ = b₂ := Subsingleton.elim b₁ b₂
    subst hb
    by_cases h : a₁ = a₂
    · subst h; simp [choiMatrix, Matrix.trace_single_eq_same]
    · simp [choiMatrix, h]
  rw [IsCompletelyPositive, hchoi]
  exact Matrix.PosSemidef.one

/-- The trace of the $n$-fold bipartite tensor power $\rho^{\otimes n}$ is $(\operatorname{Tr}\rho)^n$. -/
@[category API, AMS 15 81]
theorem trace_bipartiteTensorPow {dA dB : ℕ} (ρ : Operator (Fin dA × Fin dB)) (n : ℕ) :
    (bipartiteTensorPow ρ n).trace = ρ.trace ^ n := by
  let e₁ : Fin (dA ^ n) × Fin (dB ^ n) ≃ (Fin n → Fin dA) × (Fin n → Fin dB) :=
    finFunctionFinEquiv.symm.prodCongr finFunctionFinEquiv.symm
  let e₂ : (Fin n → Fin dA) × (Fin n → Fin dB) ≃ (Fin n → Fin dA × Fin dB) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : Fin (dA ^ n) × Fin (dB ^ n) ≃ (Fin n → Fin dA × Fin dB) := e₁.trans e₂
  have hsum : (bipartiteTensorPow ρ n).trace =
      ∑ f : Fin n → Fin dA × Fin dB, ∏ i : Fin n, ρ (f i) (f i) := by
    change (∑ u : Fin (dA ^ n) × Fin (dB ^ n),
        ∏ i : Fin n, ρ (e u i) (e u i)) = _
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hps : (∑ f : Fin n → Fin dA × Fin dB, ∏ i : Fin n, ρ (f i) (f i)) =
      ∏ _i : Fin n, ∑ p : Fin dA × Fin dB, ρ p p :=
    (Fintype.prod_sum (fun (_ : Fin n) (p : Fin dA × Fin dB) => ρ p p)).symm
  rw [hsum, hps]
  simp [Matrix.trace, Matrix.diag]

/-- Rate $0$ is always achievable for one-way entanglement distillation from any density matrix. -/
@[category test, AMS 15 47 81 94]
theorem isAchievableOneWayDistillRate_zero {dA dB : ℕ}
    {ρ : Operator (Fin dA × Fin dB)} (hρ : IsDensityMatrix ρ) :
    IsAchievableOneWayDistillRate ρ 0 := by
  refine ⟨le_rfl, fun ε hε => ⟨1, fun n _ _ => ?_⟩⟩
  let Φ : Operator (Fin (dA ^ n)) →ₗ[ℂ] Operator (Fin 1) :=
    { toFun := fun X => X.trace • (1 : Operator (Fin 1))
      map_add' := fun X Y => by simp [Matrix.trace_add, add_smul]
      map_smul' := fun c X => by simp [Matrix.trace_smul, mul_smul] }
  let Ψ : Operator (Fin (dB ^ n)) →ₗ[ℂ] Operator (Fin 1) :=
    { toFun := fun X => X.trace • (1 : Operator (Fin 1))
      map_add' := fun X Y => by simp [Matrix.trace_add, add_smul]
      map_smul' := fun c X => by simp [Matrix.trace_smul, mul_smul] }
  refine ⟨1, tensorLinearMap Φ Ψ, Nat.zero_lt_one, ?_, ?_, ?_⟩
  · simp; linarith
  · refine ⟨1, fun _ => Φ, fun _ => Ψ, ?_, fun _ => isQuantumChannel_tracePrepare, by simp⟩
    exact ⟨fun _ => isQuantumChannel_tracePrepare.1,
      by simpa using isQuantumChannel_tracePrepare.2⟩
  · have hval : tensorLinearMap Φ Ψ (bipartiteTensorPow ρ n) = maximallyEntangledState 1 := by
      ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
      have hu₁ : u₁ = 0 := Subsingleton.elim u₁ 0
      have hu₂ : u₂ = 0 := Subsingleton.elim u₂ 0
      have hv₁ : v₁ = 0 := Subsingleton.elim v₁ 0
      have hv₂ : v₂ = 0 := Subsingleton.elim v₂ 0
      subst hu₁ hu₂ hv₁ hv₂
      have hsum : tensorLinearMap Φ Ψ (bipartiteTensorPow ρ n) (0, 0) (0, 0) =
          (bipartiteTensorPow ρ n).trace := by
        change (∑ a₁ : Fin (dA ^ n), ∑ a₂ : Fin (dA ^ n), ∑ b₁ : Fin (dB ^ n), ∑ b₂ : Fin (dB ^ n),
            bipartiteTensorPow ρ n (a₁, b₁) (a₂, b₂) *
              ((Matrix.single a₁ a₂ (1 : ℂ)).trace • (1 : Operator (Fin 1))) 0 0 *
              ((Matrix.single b₁ b₂ (1 : ℂ)).trace • (1 : Operator (Fin 1))) 0 0) =
          (bipartiteTensorPow ρ n).trace
        have hdiagA : ∀ a₁ a₂ : Fin (dA ^ n),
            (Matrix.single a₁ a₂ (1 : ℂ)).trace = if a₁ = a₂ then 1 else 0 := fun a₁ a₂ => by
          by_cases h : a₁ = a₂
          · subst h; simp [Matrix.trace_single_eq_same]
          · simp [h]
        have hdiagB : ∀ b₁ b₂ : Fin (dB ^ n),
            (Matrix.single b₁ b₂ (1 : ℂ)).trace = if b₁ = b₂ then 1 else 0 := fun b₁ b₂ => by
          by_cases h : b₁ = b₂
          · subst h; simp [Matrix.trace_single_eq_same]
          · simp [h]
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          hdiagA, hdiagB, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
      rw [hsum, trace_bipartiteTensorPow, hρ.2, one_pow]
      simp [maximallyEntangledState, vecMulVec]
    rw [hval, traceNorm_sub_self]
    exact le_of_lt hε

/-- Rate $0$ is always achievable for two-way entanglement distillation from any density matrix. -/
@[category test, AMS 15 47 81 94]
theorem isAchievableDistillRate_zero {dA dB : ℕ}
    {ρ : Operator (Fin dA × Fin dB)} (hρ : IsDensityMatrix ρ) :
    IsAchievableDistillRate ρ 0 :=
  (isAchievableOneWayDistillRate_zero hρ).toTwoWay

/-- Rate $0$ is always achievable for secret key distillation from any density matrix. -/
@[category test, AMS 15 47 81 94]
theorem isAchievableKeyRate_zero {dA dB : ℕ}
    {ρ : Operator (Fin dA × Fin dB)} (hρ : IsDensityMatrix ρ) :
    IsAchievableKeyRate ρ 0 :=
  (isAchievableDistillRate_zero hρ).toKeyRate

/-- A constant entanglement measure is not lockable. -/
@[category test, AMS 81 94]
theorem not_isLockable_const (c : ℝ) :
    ¬ IsLockable (fun {_ _} _ => c) := by
  intro h
  obtain ⟨_, _, _, -, hgt⟩ := h 0
  linarith

end APILemmas

section MainProblems

/--
**Open Quantum Problem 25, Part 1 (Two-way distillable entanglement).**
Is two-way distillable entanglement $D_\leftrightarrow$ lockable?

Equivalently, can discarding a single local qubit from a bipartite state $\rho_{aA:B}$ reduce
$D_\leftrightarrow$ by an arbitrarily large amount? See [HHHO05, KW05].
-/
@[category research open, question, AMS 15 47 81 94]
theorem lockable_entanglement_measures.parts.two_way_distillable :
    IsLockable distillableEntanglement := by
  sorry

/--
**Open Quantum Problem 25, Part 2 (Secret key rate).**
Is the distillable secret key rate $K_D$ lockable?

Equivalently, can discarding a single local qubit from a bipartite state $\rho_{aA:B}$ reduce
$K_D$ by an arbitrarily large amount? Note that $K_D$ is known not to be *E-lockable* [CEHHOR07],
whereas *AB-lockability* (loss of a local qubit by Alice or Bob) remains open [HHHO05, KW05,
HSKSY21].
-/
@[category research open, question, AMS 15 47 81 94]
theorem lockable_entanglement_measures.parts.secret_key_rate :
    IsLockable distillableKey := by
  sorry

/--
Horodecki, Horodecki, Horodecki and Oppenheim [HHHO05]: **one-way distillable entanglement**
$D_\to$ is lockable by a single qubit.
-/
@[category research solved, AMS 15 47 81 94]
theorem lockable_entanglement_measures.variants.one_way_distillable :
    IsLockable oneWayDistillableEntanglement := by
  sorry

/--
Horodecki, Horodecki, Horodecki and Oppenheim [HHHO05]: **entanglement of formation** $E_F$ is
lockable by a single qubit.
-/
@[category research solved, AMS 15 47 81 94]
theorem lockable_entanglement_measures.variants.entanglement_of_formation :
    IsLockable entanglementOfFormation := by
  sorry

/--
Horodecki, Horodecki, Horodecki and Oppenheim [HHHO05]: **entanglement cost** $E_C$ is lockable
by a single qubit.
-/
@[category research solved, AMS 15 47 81 94]
theorem lockable_entanglement_measures.variants.entanglement_cost :
    IsLockable entanglementCost := by
  sorry

/--
Horodecki, Horodecki, Horodecki and Oppenheim [HHHO05]: **logarithmic negativity** $E_N$ is
lockable by a single qubit.
-/
@[category research solved, AMS 15 47 81 94]
theorem lockable_entanglement_measures.variants.logarithmic_negativity :
    IsLockable logarithmicNegativity := by
  sorry

/--
Christandl and Winter [CW05]: **squashed entanglement** $E_{\mathrm{sq}}$ is lockable by a single
qubit.
-/
@[category research solved, AMS 15 47 81 94]
theorem lockable_entanglement_measures.variants.squashed_entanglement :
    IsLockable squashedEntanglement := by
  sorry

/--
Horodecki, Horodecki, Horodecki and Oppenheim [HHHO05]: **relative entropy of entanglement**
$E_R$ is not lockable; discarding a single local qubit can reduce $E_R$ by at most $2$.
-/
@[category research solved, AMS 15 47 81 94]
theorem lockable_entanglement_measures.variants.relative_entropy_drop_le_two
    {dA dB : ℕ} (ρ : Operator ((Fin 2 × Fin dA) × Fin dB)) (hρ : IsDensityMatrix ρ) :
    relativeEntropyOfEntanglement (reindexAliceQubit ρ) -
      relativeEntropyOfEntanglement (dropAliceQubit ρ) ≤ 2 := by
  sorry

/--
Horodecki, Horodecki, Horodecki and Oppenheim [HHHO05]: **relative entropy of entanglement**
$E_R$ is not lockable.
-/
@[category research solved, AMS 15 47 81 94]
theorem lockable_entanglement_measures.variants.relative_entropy_non_lockable :
    ¬ IsLockable relativeEntropyOfEntanglement := by
  intro h
  obtain ⟨_, _, ρ, hρ, hgt⟩ := h 2
  linarith [lockable_entanglement_measures.variants.relative_entropy_drop_le_two ρ hρ]

end MainProblems

end

end OpenQuantumProblem25
