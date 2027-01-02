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
# Open Quantum Problem 5: Maximally entangled mixed states

**Problem:** Among all density operators of two qubits with the same spectrum, one may look for
those maximizing some measure of entanglement. Ishizaka and Hiroshima [IH00] and Verstraete,
Audenaert, De Bie, and De Moor [VADD01] showed that for any fixed spectrum
$\lambda_1 \ge \lambda_2 \ge \lambda_3 \ge \lambda_4 \ge 0$ ($\sum_i \lambda_i = 1$), the same
local-unitary equivalence class of *maximally entangled mixed states* (MEMS), represented by
$$\rho_{\vec{\lambda}} = \lambda_1 |\Phi_1\rangle\langle\Phi_1|
  + \lambda_2 |01\rangle\langle 01|
  + \lambda_3 |\Phi_2\rangle\langle\Phi_2|
  + \lambda_4 |10\rangle\langle 10|,$$
simultaneously maximizes the entanglement of formation, the relative entropy of entanglement, and
the negativity. Open Quantum Problem 5 asks whether the same states maximize *arbitrary*
entanglement monotones.

**Resolution (negative):** De Vicente [dV24] answered the question in the negative. For rank-2
spectra $(\lambda, 1 - \lambda, 0, 0)$ with $\lambda \in (2/3, 1)$, he showed that the MEMS
$\rho_\lambda = \lambda |\Phi_1\rangle\langle\Phi_1| + (1 - \lambda) |01\rangle\langle 01|$ cannot
be transformed into the isospectral Bell-diagonal state
$\sigma_\lambda = \lambda |\Phi_1\rangle\langle\Phi_1| + (1 - \lambda) |\Phi_3\rangle\langle\Phi_3|$
by any local operations and classical communication (LOCC) protocol, or even by any
*non-entangling* (NE) completely positive trace-preserving map. Consequently:
- No state with spectrum $(\lambda, 1 - \lambda, 0, 0)$ ($\lambda \in (2/3, 1)$) can be converted
  via LOCC (or NE) into all isospectral states (`no_non_entangling_universal_state`).
- Using Vidal's optimal LOCC conversion probability $E_\lambda(\rho) = P_{\mathrm{LOCC}}(\rho \to
  \sigma_\lambda)$ [Vi00], which is an entanglement monotone with $E_\lambda(\sigma_\lambda) = 1$
  and $E_\lambda(\rho_\lambda) < 1$, the state $\rho_\lambda$ does not maximize every entanglement
  monotone over its isospectral class (`maximally_entangled_mixed_states`), and in fact no single
  isospectral state maximizes all entanglement monotones (`no_universal_maximizer`).

**Variants and follow-up:**
- **Weaker spectral constraints:** For fixed purity (linear entropy) or fixed von Neumann entropy,
  Munro, James, White, and Kwiat [MJWK01] identified MEMS for concurrence/tangle, and Wei et al.
  [WNGKMV03] showed that the maximizing states already depend on the choice of entanglement measure
  (negativity versus entanglement of formation) (`fixed_purity_measure_dependent`).
- **Higher dimensions:** Embedding the two-qubit rank-2 counterexample into
  $\mathbb{C}^N \otimes \mathbb{C}^M$ ($N, M \ge 2$) shows that universal fixed-spectrum maximizers
  do not exist in higher dimensions either (`higher_dim_no_universal_maximizer`).
- **Remaining open question:** Camacho and de Vicente [CdV26] extended the nonexistence of
  LOCC-universal MEMS to all non-absolutely-separable rank-2 and rank-3 two-qubit spectra and to a
  large class of rank-4 spectra. Whether *any* mixed (rank $\ge 2$), non-absolutely-separable
  two-qubit spectrum admits an LOCC-universal maximally entangled mixed state remains open
  (`exists_mixed_entangled_spectrum_with_locc_mems`).

*References:*
- Open Quantum Problems, Problem 5:
  <https://oqp.iqoqi.oeaw.ac.at/maximally-entangled-mixed-states>
- Formal Conjectures issue #3405:
  <https://github.com/google-deepmind/formal-conjectures/issues/3405>
- [KW05] O. Krüger and R. F. Werner, *Some Open Problems in Quantum Information Theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166) (2005), Problem 5.
- [Vi00] G. Vidal, *Entanglement monotones*, J. Mod. Opt. 47, 355–376 (2000),
  [arXiv:quant-ph/9807077](https://arxiv.org/abs/quant-ph/9807077).
- [IH00] S. Ishizaka and T. Hiroshima, *Maximally entangled mixed states under nonlocal unitary
  operations in two qubits*, Phys. Rev. A 62, 022310 (2000),
  [arXiv:quant-ph/0003023](https://arxiv.org/abs/quant-ph/0003023).
- [VADD01] F. Verstraete, K. Audenaert, T. De Bie, and B. De Moor,
  *Maximally entangled mixed states of two qubits*, Phys. Rev. A 64, 012316 (2001),
  [arXiv:quant-ph/0011110](https://arxiv.org/abs/quant-ph/0011110).
- [MJWK01] W. J. Munro, D. F. V. James, A. G. White, and P. G. Kwiat,
  *Maximizing the entanglement of two mixed qubits*, Phys. Rev. A 64, 030302(R) (2001),
  [arXiv:quant-ph/0103113](https://arxiv.org/abs/quant-ph/0103113).
- [WNGKMV03] T.-C. Wei, K. Nemoto, P. M. Goldbart, P. G. Kwiat, W. J. Munro, and F. Verstraete,
  *Maximal entanglement versus entropy for mixed quantum states*, Phys. Rev. A 67, 022110 (2003),
  [arXiv:quant-ph/0208138](https://arxiv.org/abs/quant-ph/0208138).
- [dV24] J. I. de Vicente, *Maximally Entangled Mixed States for a Fixed Spectrum Do Not Always
  Exist*, Phys. Rev. Lett. 133, 050202 (2024),
  [arXiv:2402.05673](https://arxiv.org/abs/2402.05673).
- [CdV26] G. Camacho and J. I. de Vicente, *Nonexistence of maximally entangled mixed states for a
  fixed spectrum*, Phys. Rev. A 113, 022416 (2026),
  [arXiv:2511.08285](https://arxiv.org/abs/2511.08285).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem5

noncomputable section

variable {ι n m : Type*}

/-! ## Quantum states, channels, LOCC instruments, and entanglement monotones -/

/-- A square complex matrix acting on a finite-dimensional Hilbert space indexed by `I`. -/
abbrev Operator (I : Type*) := Matrix I I ℂ

/-- A linear superoperator acting on matrices indexed by `I`. -/
abbrev SuperOp (I : Type*) := Operator I →ₗ[ℂ] Operator I

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix [Fintype ι] (ρ : Operator ι) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Two operators are isospectral (unitarily equivalent) if $\sigma = U \rho U^\dagger$ for some
unitary $U$. For Hermitian matrices (and in particular density matrices), this is equivalent to
having the same multiset of eigenvalues. -/
def IsIsospectral [Fintype ι] [DecidableEq ι] (ρ σ : Operator ι) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup ι ℂ, σ = U * ρ * star U

/-- Two bipartite operators are local-unitarily (LU) equivalent if
$\sigma = (U \otimes V) \rho (U \otimes V)^\dagger$ for local unitaries $U, V$. -/
def IsLUEquivalent [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (ρ σ : Operator (n × m)) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup n ℂ, ∃ V ∈ Matrix.unitaryGroup m ℂ,
    σ = (U ⊗ₖ V) * ρ * star (U ⊗ₖ V)

/-- A bipartite state on $\mathbb{C}^n \otimes \mathbb{C}^m$ is separable if it is a finite convex
combination $\sum_i p_i\, \alpha_i \otimes \beta_i$ of products of density matrices. -/
def IsSeparable [Fintype n] [Fintype m] (ρ : Operator (n × m)) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (α : Fin r → Operator n) (β : Fin r → Operator m),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityMatrix (α i)) ∧
      (∀ i, IsDensityMatrix (β i)) ∧ ρ = ∑ i, (p i : ℂ) • (α i ⊗ₖ β i)

/-- The partial transpose $\rho^{T_2}$ on the second tensor factor, defined by
$(X \otimes Y)^{T_2} = X \otimes Y^\intercal$ on simple tensors and extended linearly. -/
def partialTranspose (X : Operator (n × m)) : Operator (n × m) :=
  fun i j => X (i.1, j.2) (j.1, i.2)

/-- The partial trace $\operatorname{Tr}_B$ over the second tensor factor. -/
def partialTraceRight [Fintype m] (X : Operator (n × m)) : Operator n :=
  fun i j => ∑ k, X (i, k) (j, k)

/-- The Choi matrix of a linear superoperator $\Phi$, with $(i, j)$ block $\Phi(E_{ij})$. -/
def choiMatrix [DecidableEq ι] (Φ : SuperOp ι) : Operator (ι × ι) :=
  fun i j => Φ (Matrix.single i.1 j.1 1) i.2 j.2

/-- A linear superoperator is completely positive iff its Choi matrix is positive semidefinite. -/
def IsCompletelyPositive [DecidableEq ι] (Φ : SuperOp ι) : Prop :=
  (choiMatrix Φ).PosSemidef

/-- A linear superoperator is trace-preserving iff $\operatorname{Tr}(\Phi(X)) = \operatorname{Tr}(X)$
for all $X$. -/
def IsTracePreserving [Fintype ι] (Φ : SuperOp ι) : Prop :=
  ∀ X : Operator ι, (Φ X).trace = X.trace

/-- A quantum channel is a completely positive, trace-preserving (CPTP) linear superoperator. -/
def IsCPTP [Fintype ι] [DecidableEq ι] (Φ : SuperOp ι) : Prop :=
  IsCompletelyPositive Φ ∧ IsTracePreserving Φ

/-- A non-entangling (NE) operation is a CPTP map that maps every separable state to a separable
state. This is the largest class of operations consistent with a one-shot resource theory of
entanglement [dV24]. -/
def IsNonEntangling [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Λ : SuperOp (n × m)) : Prop :=
  IsCPTP Λ ∧ ∀ ρ : Operator (n × m), IsSeparable ρ → IsSeparable (Λ ρ)

/-- A finite quantum instrument is a finite family of completely positive maps whose sum is
trace-preserving. -/
def IsInstrument [Fintype ι] [DecidableEq ι] {k : ℕ} (Φ : Fin k → SuperOp ι) : Prop :=
  (∀ i, IsCompletelyPositive (Φ i)) ∧ IsTracePreserving (∑ i, Φ i)

/-- The local superoperator $\Phi \otimes \mathrm{id}_m$ acting on the first tensor factor. -/
def tensorIdRight (Φ : SuperOp n) : SuperOp (n × m) where
  toFun X := Matrix.of fun i j => Φ (Matrix.of fun a b => X (a, i.2) (b, j.2)) i.1 j.1
  map_add' X Y := by
    ext i j
    have h : (Matrix.of fun a b => (X + Y) (a, i.2) (b, j.2)) =
        (Matrix.of fun a b => X (a, i.2) (b, j.2)) + (Matrix.of fun a b => Y (a, i.2) (b, j.2)) := by
      ext a b; rfl
    change Φ (Matrix.of fun a b => (X + Y) (a, i.2) (b, j.2)) i.1 j.1 = _
    rw [h, map_add]
    rfl
  map_smul' c X := by
    ext i j
    have h : (Matrix.of fun a b => (c • X) (a, i.2) (b, j.2)) =
        c • (Matrix.of fun a b => X (a, i.2) (b, j.2)) := by
      ext a b; rfl
    change Φ (Matrix.of fun a b => (c • X) (a, i.2) (b, j.2)) i.1 j.1 = _
    rw [h, map_smul]
    rfl

/-- The local superoperator $\mathrm{id}_n \otimes \Psi$ acting on the second tensor factor. -/
def idTensorLeft (Ψ : SuperOp m) : SuperOp (n × m) where
  toFun X := Matrix.of fun i j => Ψ (Matrix.of fun a b => X (i.1, a) (j.1, b)) i.2 j.2
  map_add' X Y := by
    ext i j
    have h : (Matrix.of fun a b => (X + Y) (i.1, a) (j.1, b)) =
        (Matrix.of fun a b => X (i.1, a) (j.1, b)) + (Matrix.of fun a b => Y (i.1, a) (j.1, b)) := by
      ext a b; rfl
    change Ψ (Matrix.of fun a b => (X + Y) (i.1, a) (j.1, b)) i.2 j.2 = _
    rw [h, map_add]
    rfl
  map_smul' c X := by
    ext i j
    have h : (Matrix.of fun a b => (c • X) (i.1, a) (j.1, b)) =
        c • (Matrix.of fun a b => X (i.1, a) (j.1, b)) := by
      ext a b; rfl
    change Ψ (Matrix.of fun a b => (c • X) (i.1, a) (j.1, b)) i.2 j.2 = _
    rw [h, map_smul]
    rfl

/-- Conjugation by a matrix $U$, i.e. $X \mapsto U X U^\dagger$, as a linear superoperator. -/
def conjSuperOp [Fintype ι] (U : Operator ι) : SuperOp ι where
  toFun X := U * X * star U
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Finite-round local operations and classical communication (LOCC) instruments on
$\mathbb{C}^n \otimes \mathbb{C}^m$, generated inductively by:
- unilocal quantum instruments on the first or second party (`localLeft`, `localRight`),
- adaptive sequential composition conditioned on classical outcomes (`compose`), and
- classical coarse-graining, reindexing, or padding of outcomes (`coarseGrain`). -/
inductive IsLOCCInstrument [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] :
    ∀ {k : ℕ}, (Fin k → SuperOp (n × m)) → Prop
  | localLeft {k : ℕ} (Φ : Fin k → SuperOp n) (hΦ : IsInstrument Φ) :
      IsLOCCInstrument (fun i => tensorIdRight (Φ i))
  | localRight {k : ℕ} (Ψ : Fin k → SuperOp m) (hΨ : IsInstrument Ψ) :
      IsLOCCInstrument (fun i => idTensorLeft (Ψ i))
  | compose {k r : ℕ} {Φ : Fin k → SuperOp (n × m)} {Ψ : Fin k → Fin r → SuperOp (n × m)}
      (hΦ : IsLOCCInstrument Φ) (hΨ : ∀ i, IsLOCCInstrument (Ψ i)) :
      IsLOCCInstrument (fun idx : Fin (k * r) =>
        (Ψ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).comp
          (Φ (finProdFinEquiv.symm idx).1))
  | coarseGrain {k l : ℕ} {Φ : Fin k → SuperOp (n × m)} (hΦ : IsLOCCInstrument Φ)
      (f : Fin k → Fin l) :
      IsLOCCInstrument (fun j => ∑ i ∈ Finset.univ.filter (fun i => f i = j), Φ i)

/-- A deterministic (1-outcome) finite-round LOCC channel. -/
def IsLOCCChannel [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Λ : SuperOp (n × m)) : Prop :=
  IsLOCCInstrument (fun (_ : Fin 1) => Λ)

/-- An *entanglement monotone* in the sense of Vidal [Vi00]: a real-valued functional on bipartite
states that is nonnegative on density matrices, vanishes on separable states, and does not increase
on average under any finite-round LOCC instrument.

Note that terms with zero outcome probability `(Φ i ρ).trace.re = 0` contribute `0` automatically
since `0 * x = 0` in `ℝ`. Note also that convexity is not required, as important entanglement
monotones (such as Vidal's optimal conversion probability $P_{\mathrm{LOCC}}(\cdot \to \sigma)$ for
a mixed target state $\sigma$ [Vi00, dV24]) are non-convex. -/
def IsEntanglementMonotone [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (E : Operator (n × m) → ℝ) : Prop :=
  (∀ ρ : Operator (n × m), IsDensityMatrix ρ → 0 ≤ E ρ) ∧
  (∀ ρ : Operator (n × m), IsSeparable ρ → E ρ = 0) ∧
  (∀ {k : ℕ} (Φ : Fin k → SuperOp (n × m)), IsLOCCInstrument Φ →
    ∀ ρ : Operator (n × m), IsDensityMatrix ρ →
      (∑ i : Fin k, (Φ i ρ).trace.re * E (((Φ i ρ).trace.re : ℂ)⁻¹ • Φ i ρ)) ≤ E ρ)

/-! ## Standard entanglement measures -/

/-- The Vidal–Werner *negativity* $\mathcal{N}(\rho) = \frac{1}{2}(\|\rho^{T_2}\|_1 - 1)$, where
$\|\rho^{T_2}\|_1 = \operatorname{Tr}|\rho^{T_2}|$ is computed via the continuous functional
calculus for $x \mapsto |x|$. On a two-qubit Bell state this equals $1/2$; Verstraete, Audenaert,
De Bie, and De Moor [VADD01] use $E_N(\rho) = 2\mathcal{N}(\rho) = \|\rho^{T_2}\|_1 - 1$. -/
def negativity [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (ρ : Operator (n × m)) : ℝ :=
  ((cfc (fun x : ℝ => |x|) (partialTranspose ρ)).trace.re - 1) / 2

/-- The von Neumann entropy $S(\rho) = -\operatorname{Tr}(\rho \ln \rho)$ (in nats), using
`Real.log 0 = 0` so that $x \mapsto -x \ln x$ is continuous on $[0, \infty)$ with value $0$ at
$0$. -/
def vonNeumannEntropy [Fintype ι] [DecidableEq ι] (ρ : Operator ι) : ℝ :=
  (cfc (fun x : ℝ => -x * Real.log x) ρ).trace.re

/-- The *entanglement of formation* $E_F(\rho)$ (in nats), defined as the convex-roof infimum of
the reduced von Neumann entropy $S(\operatorname{Tr}_B(|\psi_i\rangle\langle\psi_i|))$ over all
finite pure-state decompositions $\rho = \sum_i p_i |\psi_i\rangle\langle\psi_i|$. -/
def entanglementOfFormation [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (ρ : Operator (n × m)) : ℝ :=
  sInf { s : ℝ | ∃ (r : ℕ) (p : Fin r → ℝ) (ψ : Fin r → n × m → ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    (∀ i, ∑ x, ‖ψ i x‖ ^ 2 = 1) ∧
    ρ = ∑ i, (p i : ℂ) • Matrix.vecMulVec (ψ i) (star (ψ i)) ∧
    s = ∑ i, p i * vonNeumannEntropy (partialTraceRight (Matrix.vecMulVec (ψ i) (star (ψ i)))) }

/-- The *relative entropy of entanglement* $E_R(\rho) = \inf_{\sigma \in \mathcal{S}} S(\rho \|
\sigma)$ (in nats). By joint convexity of quantum relative entropy, restricting the infimum to
positive definite separable states $\sigma$ yields the same infimum while keeping $\ln \sigma$
well-defined everywhere. -/
def relativeEntropyOfEntanglement [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (ρ : Operator (n × m)) : ℝ :=
  sInf { s : ℝ | ∃ σ : Operator (n × m), IsSeparable σ ∧ σ.PosDef ∧
    s = (cfc (fun x : ℝ => x * Real.log x) ρ - ρ * cfc Real.log σ).trace.re }

/-! ## Bell basis, Verstraete–Audenaert–De Moor MEMS, and de Vicente's states -/

/-- Projector $|\Phi_1\rangle\langle\Phi_1|$ onto the Bell state
$|\Phi_1\rangle = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$. -/
def bellPhi1 : Operator (Fin 2 × Fin 2) :=
  let v : Fin 2 × Fin 2 → ℂ := fun i => if i = (0, 0) ∨ i = (1, 1) then 1 else 0
  (2 : ℂ)⁻¹ • Matrix.vecMulVec v (star v)

/-- Projector $|\Phi_2\rangle\langle\Phi_2|$ onto the Bell state
$|\Phi_2\rangle = \frac{1}{\sqrt{2}}(|00\rangle - |11\rangle)$. -/
def bellPhi2 : Operator (Fin 2 × Fin 2) :=
  let v : Fin 2 × Fin 2 → ℂ := fun i => if i = (0, 0) then 1 else if i = (1, 1) then -1 else 0
  (2 : ℂ)⁻¹ • Matrix.vecMulVec v (star v)

/-- Projector $|\Phi_3\rangle\langle\Phi_3|$ onto the Bell state
$|\Phi_3\rangle = \frac{1}{\sqrt{2}}(|10\rangle + |01\rangle)$. -/
def bellPhi3 : Operator (Fin 2 × Fin 2) :=
  let v : Fin 2 × Fin 2 → ℂ := fun i => if i = (0, 1) ∨ i = (1, 0) then 1 else 0
  (2 : ℂ)⁻¹ • Matrix.vecMulVec v (star v)

/-- Projector $|\Phi_4\rangle\langle\Phi_4|$ onto the Bell state
$|\Phi_4\rangle = \frac{1}{\sqrt{2}}(|10\rangle - |01\rangle)$. -/
def bellPhi4 : Operator (Fin 2 × Fin 2) :=
  let v : Fin 2 × Fin 2 → ℂ := fun i => if i = (1, 0) then 1 else if i = (0, 1) then -1 else 0
  (2 : ℂ)⁻¹ • Matrix.vecMulVec v (star v)

/-- The canonical two-qubit maximally entangled mixed state (MEMS) of Ishizaka–Hiroshima [IH00]
and Verstraete–Audenaert–De Bie–De Moor [VADD01] (in the form of [dV24, Eq. (6)]) for ordered
spectrum $(\lambda_1, \lambda_2, \lambda_3, \lambda_4)$:
$$\rho_{\vec{\lambda}} = \lambda_1 \Phi_1 + \lambda_2 |01\rangle\langle 01|
  + \lambda_3 \Phi_2 + \lambda_4 |10\rangle\langle 10|.$$ -/
def memsState (μ₁ μ₂ μ₃ μ₄ : ℝ) : Operator (Fin 2 × Fin 2) :=
  (μ₁ : ℂ) • bellPhi1 + (μ₂ : ℂ) • Matrix.single (0, 1) (0, 1) 1 +
  (μ₃ : ℂ) • bellPhi2 + (μ₄ : ℂ) • Matrix.single (1, 0) (1, 0) 1

/-- De Vicente's rank-2 MEMS state $\rho_r = r \Phi_1 + (1 - r) |01\rangle\langle 01|$
([dV24, Eq. (7)]). -/
def deVicenteRho (r : ℝ) : Operator (Fin 2 × Fin 2) :=
  memsState r (1 - r) 0 0

/-- De Vicente's isospectral rank-2 Bell-diagonal state $\sigma_r = r \Phi_1 + (1 - r) \Phi_3$
([dV24, Eq. (7)]). -/
def deVicenteSigma (r : ℝ) : Operator (Fin 2 × Fin 2) :=
  (r : ℂ) • bellPhi1 + ((1 - r : ℝ) : ℂ) • bellPhi3

/-! ## Basic API and unit tests -/

/-- Isospectrality is reflexive. -/
@[category API, AMS 15 81]
theorem isIsospectral_refl [Fintype ι] [DecidableEq ι] (ρ : Operator ι) :
    IsIsospectral ρ ρ :=
  ⟨1, one_mem _, by simp⟩

/-- Isospectrality is symmetric. -/
@[category API, AMS 15 81]
theorem isIsospectral_symm [Fintype ι] [DecidableEq ι] {ρ σ : Operator ι}
    (h : IsIsospectral ρ σ) : IsIsospectral σ ρ := by
  obtain ⟨U, hU, rfl⟩ := h
  refine ⟨star U, Matrix.mem_unitaryGroup_iff.mpr (by rw [star_star]; exact Matrix.mem_unitaryGroup_iff'.mp hU), ?_⟩
  rw [star_star, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.mul_one]

/-- Isospectrality is transitive. -/
@[category API, AMS 15 81]
theorem isIsospectral_trans [Fintype ι] [DecidableEq ι] {ρ σ τ : Operator ι}
    (h₁ : IsIsospectral ρ σ) (h₂ : IsIsospectral σ τ) : IsIsospectral ρ τ := by
  obtain ⟨U, hU, rfl⟩ := h₁
  obtain ⟨V, hV, rfl⟩ := h₂
  refine ⟨V * U, mul_mem hV hU, ?_⟩
  simp [Matrix.mul_assoc]

/-- Local unitary equivalence is reflexive. -/
@[category API, AMS 15 81]
theorem isLUEquivalent_refl [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (ρ : Operator (n × m)) : IsLUEquivalent ρ ρ :=
  ⟨1, one_mem _, 1, one_mem _, by simp⟩

/-- Local unitary equivalence implies isospectrality. -/
@[category API, AMS 15 81]
theorem IsLUEquivalent.isIsospectral [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {ρ σ : Operator (n × m)} (h : IsLUEquivalent ρ σ) : IsIsospectral ρ σ := by
  obtain ⟨U, hU, V, hV, rfl⟩ := h
  have hstar : star (U ⊗ₖ V) = star U ⊗ₖ star V := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp [Matrix.star_apply]
  refine ⟨U ⊗ₖ V, ?_, rfl⟩
  rw [Matrix.mem_unitaryGroup_iff, hstar, ← Matrix.mul_kronecker_mul,
    Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mem_unitaryGroup_iff.mp hV, Matrix.one_kronecker_one]

/-- A product of density matrices is separable. -/
@[category test, AMS 15 81]
theorem isSeparable_kronecker [Fintype n] [Fintype m] {α : Operator n} {β : Operator m}
    (hα : IsDensityMatrix α) (hβ : IsDensityMatrix β) : IsSeparable (α ⊗ₖ β) :=
  ⟨1, fun _ => 1, fun _ => α, fun _ => β, by simp, by simp, fun _ => hα, fun _ => hβ, by simp⟩

/-- Every separable state is a density matrix. -/
@[category API, AMS 15 81]
theorem IsSeparable.isDensityMatrix [Fintype n] [Fintype m] {ρ : Operator (n × m)}
    (h : IsSeparable ρ) : IsDensityMatrix ρ := by
  obtain ⟨r, p, α, β, hp, hsum, hα, hβ, rfl⟩ := h
  refine ⟨Matrix.posSemidef_sum _ fun i _ =>
    ((hα i).1.kronecker (hβ i).1).smul (Complex.zero_le_real.mpr (hp i)), ?_⟩
  simpa [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker, (hα _).2, (hβ _).2] using
    congrArg Complex.ofReal hsum

/-- The partial transpose of a separable state is positive semidefinite. -/
@[category API, AMS 15 81]
theorem IsSeparable.partialTranspose_posSemidef [Fintype n] [Fintype m] {ρ : Operator (n × m)}
    (h : IsSeparable ρ) : (partialTranspose ρ).PosSemidef := by
  obtain ⟨r, p, α, β, hp, -, hα, hβ, rfl⟩ := h
  have hpt : partialTranspose (∑ i, (p i : ℂ) • (α i ⊗ₖ β i)) =
      ∑ i, (p i : ℂ) • (α i ⊗ₖ (β i)ᵀ) := by
    ext i j
    simp [partialTranspose, Matrix.sum_apply]
  rw [hpt]
  exact Matrix.posSemidef_sum _ fun i _ =>
    ((hα i).1.kronecker (hβ i).1.transpose).smul (Complex.zero_le_real.mpr (hp i))

open scoped MatrixOrder in
/-- Every separable state has zero negativity. -/
@[category API, AMS 15 81 94]
theorem IsSeparable.negativity_eq_zero [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {ρ : Operator (n × m)} (h : IsSeparable ρ) : negativity ρ = 0 := by
  have hpt : (partialTranspose ρ).PosSemidef := h.partialTranspose_posSemidef
  have habs : cfc (fun x : ℝ => |x|) (partialTranspose ρ) = partialTranspose ρ := by
    calc
      cfc (fun x : ℝ => |x|) (partialTranspose ρ)
        = cfc (fun x : ℝ => x) (partialTranspose ρ) :=
          cfc_congr fun x hx => abs_of_nonneg (spectrum_nonneg_of_nonneg hpt.nonneg hx)
      _ = partialTranspose ρ := cfc_id' ℝ (partialTranspose ρ) (ha := hpt.isHermitian)
  have htr : (partialTranspose ρ).trace = 1 := by
    have h1 : (partialTranspose ρ).trace = ρ.trace := by
      simp [Matrix.trace, Matrix.diag, partialTranspose]
    rw [h1, h.isDensityMatrix.2]
  simp [negativity, habs, htr]

/-- $(\Phi \otimes \mathrm{id})(A \otimes B) = \Phi(A) \otimes B$. -/
@[category test, AMS 15 81]
theorem tensorIdRight_kronecker (Φ : SuperOp n) (A : Operator n) (B : Operator m) :
    tensorIdRight Φ (A ⊗ₖ B) = Φ A ⊗ₖ B := by
  ext i j
  have h : (Matrix.of fun a b => (A ⊗ₖ B) (a, i.2) (b, j.2)) = B i.2 j.2 • A := by
    ext a b
    simp [mul_comm]
  change Φ (Matrix.of fun a b => (A ⊗ₖ B) (a, i.2) (b, j.2)) i.1 j.1 = _
  rw [h, map_smul]
  simp [mul_comm]

/-- $(\mathrm{id} \otimes \Psi)(A \otimes B) = A \otimes \Psi(B)$. -/
@[category test, AMS 15 81]
theorem idTensorLeft_kronecker (Ψ : SuperOp m) (A : Operator n) (B : Operator m) :
    idTensorLeft Ψ (A ⊗ₖ B) = A ⊗ₖ Ψ B := by
  ext i j
  have h : (Matrix.of fun a b => (A ⊗ₖ B) (i.1, a) (j.1, b)) = A i.1 j.1 • B := by
    ext a b
    simp
  change Ψ (Matrix.of fun a b => (A ⊗ₖ B) (i.1, a) (j.1, b)) i.2 j.2 = _
  rw [h, map_smul]
  simp

/-- Conjugation by a matrix $U$ is completely positive. -/
@[category API, AMS 15 81]
theorem isCompletelyPositive_conjSuperOp [Fintype ι] [DecidableEq ι] (U : Operator ι) :
    IsCompletelyPositive (conjSuperOp U) := by
  let v : ι × ι → ℂ := fun p => U p.2 p.1
  have hchoi : choiMatrix (conjSuperOp U) = Matrix.vecMulVec v (star v) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [choiMatrix, conjSuperOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMulVec_apply,
      Pi.star_apply, v, Matrix.mul_apply, Matrix.single_apply, Matrix.star_apply]
    simp [ite_and]
  rw [IsCompletelyPositive, hchoi]
  exact Matrix.posSemidef_vecMulVec_self_star v

/-- Conjugation by a unitary matrix $U$ is trace-preserving. -/
@[category API, AMS 15 81]
theorem isTracePreserving_conjSuperOp [Fintype ι] [DecidableEq ι] {U : Operator ι}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : IsTracePreserving (conjSuperOp U) := by
  intro X
  change (U * X * star U).trace = X.trace
  rw [Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul]

/-- Local unitary conjugation $X \mapsto (U \otimes V) X (U \otimes V)^\dagger$ is a finite-round
LOCC channel. -/
@[category API, AMS 15 81 94]
theorem isLOCCChannel_localUnitary [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {U : Operator n} {V : Operator m}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hV : V ∈ Matrix.unitaryGroup m ℂ) :
    IsLOCCChannel (conjSuperOp (U ⊗ₖ V)) := by
  have hL : IsLOCCInstrument (fun (_ : Fin 1) => tensorIdRight (m := m) (conjSuperOp U)) :=
    IsLOCCInstrument.localLeft (fun _ => conjSuperOp U)
      ⟨fun _ => isCompletelyPositive_conjSuperOp U,
        by simpa using isTracePreserving_conjSuperOp hU⟩
  have hR : IsLOCCInstrument (fun (_ : Fin 1) => idTensorLeft (n := n) (conjSuperOp V)) :=
    IsLOCCInstrument.localRight (fun _ => conjSuperOp V)
      ⟨fun _ => isCompletelyPositive_conjSuperOp V,
        by simpa using isTracePreserving_conjSuperOp hV⟩
  have hcomp := IsLOCCInstrument.compose hL (fun _ => hR)
  have hstar : star (U ⊗ₖ V) = star U ⊗ₖ star V := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp [Matrix.star_apply]
  have hkron (A : Operator n) (B : Operator m) :
      conjSuperOp (U ⊗ₖ V) (A ⊗ₖ B) =
        idTensorLeft (n := n) (conjSuperOp V) (tensorIdRight (m := m) (conjSuperOp U) (A ⊗ₖ B)) := by
    rw [tensorIdRight_kronecker, idTensorLeft_kronecker]
    change (U ⊗ₖ V) * (A ⊗ₖ B) * star (U ⊗ₖ V) = (U * A * star U) ⊗ₖ (V * B * star V)
    rw [hstar, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have heq : (fun (_ : Fin 1) => conjSuperOp (U ⊗ₖ V)) =
      (fun _ : Fin (1 * 1) =>
        (idTensorLeft (n := n) (conjSuperOp V)).comp (tensorIdRight (m := m) (conjSuperOp U))) := by
    funext _
    apply LinearMap.ext
    intro X
    have hX : X = ∑ a : n × m, ∑ b : n × m,
        X a b • (Matrix.single a.1 b.1 (1 : ℂ) ⊗ₖ Matrix.single a.2 b.2 (1 : ℂ)) := by
      simpa [Matrix.single_kronecker_single, Matrix.smul_single] using Matrix.matrix_eq_sum_single X
    conv_lhs => rw [hX]
    conv_rhs => rw [hX]
    simp only [map_sum, map_smul, LinearMap.comp_apply, hkron]
  rw [IsLOCCChannel, heq]
  exact hcomp

/-- Every entanglement monotone is non-increasing under deterministic LOCC channels (whose output
preserves trace `1`). -/
@[category API, AMS 15 81 94]
theorem IsEntanglementMonotone.le_of_isLOCCChannel [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {E : Operator (n × m) → ℝ} (hE : IsEntanglementMonotone E)
    {Λ : SuperOp (n × m)} (hΛ : IsLOCCChannel Λ) (hTP : IsTracePreserving Λ)
    {ρ : Operator (n × m)} (hρ : IsDensityMatrix ρ) : E (Λ ρ) ≤ E ρ := by
  have h := hE.2.2 (fun (_ : Fin 1) => Λ) hΛ ρ hρ
  simpa [hTP ρ, hρ.2] using h

/-- Every entanglement monotone is invariant under local unitary transformations. -/
@[category API, AMS 15 81 94]
theorem IsEntanglementMonotone.eq_of_isLUEquivalent [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {E : Operator (n × m) → ℝ} (hE : IsEntanglementMonotone E)
    {ρ σ : Operator (n × m)} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hLU : IsLUEquivalent ρ σ) : E σ = E ρ := by
  obtain ⟨U, hU, V, hV, rfl⟩ := hLU
  have hstar : star (U ⊗ₖ V) = star U ⊗ₖ star V := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp [Matrix.star_apply]
  have hUs : star U ∈ Matrix.unitaryGroup n ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by rw [star_star]; exact Matrix.mem_unitaryGroup_iff'.mp hU)
  have hVs : star V ∈ Matrix.unitaryGroup m ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by rw [star_star]; exact Matrix.mem_unitaryGroup_iff'.mp hV)
  have hUV : U ⊗ₖ V ∈ Matrix.unitaryGroup (n × m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, hstar, ← Matrix.mul_kronecker_mul,
      Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mem_unitaryGroup_iff.mp hV, Matrix.one_kronecker_one]
  have hle₁ : E ((U ⊗ₖ V) * ρ * star (U ⊗ₖ V)) ≤ E ρ :=
    hE.le_of_isLOCCChannel (isLOCCChannel_localUnitary hU hV)
      (isTracePreserving_conjSuperOp hUV) hρ
  have hinv : conjSuperOp (star U ⊗ₖ star V) ((U ⊗ₖ V) * ρ * star (U ⊗ₖ V)) = ρ := by
    change (star U ⊗ₖ star V) * ((U ⊗ₖ V) * ρ * star (U ⊗ₖ V)) * star (star U ⊗ₖ star V) = ρ
    rw [← hstar, star_star, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mem_unitaryGroup_iff'.mp hUV, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mem_unitaryGroup_iff'.mp hUV, Matrix.mul_one]
  have hUVs : star U ⊗ₖ star V ∈ Matrix.unitaryGroup (n × m) ℂ := by
    rw [← hstar, Matrix.mem_unitaryGroup_iff, star_star]
    exact Matrix.mem_unitaryGroup_iff'.mp hUV
  have hle₂ : E ρ ≤ E ((U ⊗ₖ V) * ρ * star (U ⊗ₖ V)) := by
    conv_lhs => rw [← hinv]
    exact hE.le_of_isLOCCChannel (isLOCCChannel_localUnitary hUs hVs)
      (isTracePreserving_conjSuperOp hUVs) hσ
  exact le_antisymm hle₁ hle₂

/-- The identically zero functional is an entanglement monotone. -/
@[category test, AMS 15 81 94]
theorem isEntanglementMonotone_zero [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] :
    IsEntanglementMonotone (fun _ : Operator (n × m) => (0 : ℝ)) :=
  ⟨fun _ _ => le_rfl, fun _ _ => rfl, fun _ _ _ _ => by simp⟩

/-- The Bell projector $\Phi_1$ is a density matrix. -/
@[category test, AMS 15 81]
theorem isDensityMatrix_bellPhi1 : IsDensityMatrix bellPhi1 := by
  refine ⟨(Matrix.posSemidef_vecMulVec_self_star _).smul
    (by norm_num [Complex.nonneg_iff] : (0 : ℂ) ≤ (2 : ℂ)⁻¹), ?_⟩
  norm_num [bellPhi1, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.vecMulVec]

/-- The Bell projector $\Phi_2$ is a density matrix. -/
@[category test, AMS 15 81]
theorem isDensityMatrix_bellPhi2 : IsDensityMatrix bellPhi2 := by
  refine ⟨(Matrix.posSemidef_vecMulVec_self_star _).smul
    (by norm_num [Complex.nonneg_iff] : (0 : ℂ) ≤ (2 : ℂ)⁻¹), ?_⟩
  norm_num [bellPhi2, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.vecMulVec]

/-- The Bell projector $\Phi_3$ is a density matrix. -/
@[category test, AMS 15 81]
theorem isDensityMatrix_bellPhi3 : IsDensityMatrix bellPhi3 := by
  refine ⟨(Matrix.posSemidef_vecMulVec_self_star _).smul
    (by norm_num [Complex.nonneg_iff] : (0 : ℂ) ≤ (2 : ℂ)⁻¹), ?_⟩
  norm_num [bellPhi3, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.vecMulVec]

/-- The MEMS state $\rho_{\vec{\lambda}}$ is a density matrix whenever $\lambda_i \ge 0$ and
$\sum_i \lambda_i = 1$. -/
@[category API, AMS 15 81]
theorem isDensityMatrix_memsState {μ₁ μ₂ μ₃ μ₄ : ℝ}
    (h1 : 0 ≤ μ₁) (h2 : 0 ≤ μ₂) (h3 : 0 ≤ μ₃) (h4 : 0 ≤ μ₄)
    (hsum : μ₁ + μ₂ + μ₃ + μ₄ = 1) : IsDensityMatrix (memsState μ₁ μ₂ μ₃ μ₄) := by
  have hsingle (u : Fin 2 × Fin 2) : IsDensityMatrix (Matrix.single u u (1 : ℂ)) := by
    refine ⟨?_, Matrix.trace_single_eq_same _ _⟩
    rw [← Matrix.diagonal_single]
    exact Matrix.posSemidef_diagonal_iff.mpr fun j => by
      by_cases h : u = j <;> simp [h, eq_comm]
  refine ⟨?_, ?_⟩
  · exact ((isDensityMatrix_bellPhi1.1.smul (Complex.zero_le_real.mpr h1)).add
      ((hsingle (0, 1)).1.smul (Complex.zero_le_real.mpr h2))).add
      (isDensityMatrix_bellPhi2.1.smul (Complex.zero_le_real.mpr h3)) |>.add
      ((hsingle (1, 0)).1.smul (Complex.zero_le_real.mpr h4))
  · simp only [memsState, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      isDensityMatrix_bellPhi1.2, isDensityMatrix_bellPhi2.2, Matrix.trace_single_eq_same, mul_one]
    exact_mod_cast hsum

/-- The involutionary unitary acting as the identity on $\operatorname{span}\{|00\rangle, |11\rangle\}$
and as the Hadamard gate on $\operatorname{span}\{|01\rangle, |10\rangle\}$, mapping
$|01\rangle\langle 01|$ to $|\Phi_3\rangle\langle\Phi_3|$ while fixing $|\Phi_1\rangle\langle\Phi_1|$. -/
def deVicenteUnitary : Operator (Fin 2 × Fin 2)
  | (0, 0), (0, 0) => 1
  | (1, 1), (1, 1) => 1
  | (0, 1), (0, 1) => ((Real.sqrt 2)⁻¹ : ℝ)
  | (0, 1), (1, 0) => ((Real.sqrt 2)⁻¹ : ℝ)
  | (1, 0), (0, 1) => ((Real.sqrt 2)⁻¹ : ℝ)
  | (1, 0), (1, 0) => -((Real.sqrt 2)⁻¹ : ℝ)
  | _, _ => 0

/-- De Vicente's rank-2 states $\rho_r = r \Phi_1 + (1 - r) |01\rangle\langle 01|$ and
$\sigma_r = r \Phi_1 + (1 - r) \Phi_3$ are isospectral for every $r \in \mathbb{R}$. -/
@[category test, AMS 15 81]
theorem isIsospectral_deVicenteRho_deVicenteSigma (r : ℝ) :
    IsIsospectral (deVicenteRho r) (deVicenteSigma r) := by
  set U := deVicenteUnitary
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hUs : star U = U := by
    rw [Matrix.star_eq_conjTranspose]
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [U, deVicenteUnitary, Matrix.conjTranspose_apply]
  have hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, hUs]
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [U, deVicenteUnitary, hs2] <;> norm_num
  have hPhi1 : U * bellPhi1 = bellPhi1 := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [U, deVicenteUnitary, bellPhi1, Matrix.vecMulVec_apply]
  have hPhi1' : bellPhi1 * U = bellPhi1 := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [U, deVicenteUnitary, bellPhi1, Matrix.vecMulVec_apply]
  have h01 : U * Matrix.single (0, 1) (0, 1) (1 : ℂ) * U = bellPhi3 := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [U, deVicenteUnitary, bellPhi3, Matrix.vecMulVec_apply, hs2]
  refine ⟨U, hU, ?_⟩
  rw [hUs]
  simp only [deVicenteRho, deVicenteSigma, memsState, Complex.ofReal_zero, zero_smul, add_zero,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hPhi1, hPhi1', h01]

/-- De Vicente's auxiliary state
$\tau = \frac{1}{2}\Phi_1 + \frac{1}{4}|01\rangle\langle 01| + \frac{1}{4}|10\rangle\langle 10|$
([dV24, Eq. (15)]) is separable, witnessed by the uniform mixture of the four product states
$|++\rangle, |--\rangle, |+i,-i\rangle, |-i,+i\rangle$. -/
@[category test, AMS 15 81]
theorem isSeparable_deVicenteWitness :
    IsSeparable (((2 : ℂ)⁻¹ • bellPhi1) + ((4 : ℂ)⁻¹ • Matrix.single (0, 1) (0, 1) 1) +
      ((4 : ℂ)⁻¹ • Matrix.single (1, 0) (1, 0) 1)) := by
  let vp : Fin 2 → ℂ := ![1, 1]
  let vm : Fin 2 → ℂ := ![1, -1]
  let vi : Fin 2 → ℂ := ![1, Complex.I]
  let vj : Fin 2 → ℂ := ![1, -Complex.I]
  let P (v : Fin 2 → ℂ) : Operator (Fin 2) := (2 : ℂ)⁻¹ • Matrix.vecMulVec v (star v)
  have hP (v : Fin 2 → ℂ) (hv : v 0 * star (v 0) + v 1 * star (v 1) = 2) :
      IsDensityMatrix (P v) := by
    refine ⟨(Matrix.posSemidef_vecMulVec_self_star v).smul
      (by norm_num [Complex.nonneg_iff] : (0 : ℂ) ≤ (2 : ℂ)⁻¹), ?_⟩
    dsimp only [P]
    rw [Matrix.trace_smul, smul_eq_mul]
    have htr : (Matrix.vecMulVec v (star v)).trace = 2 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.vecMulVec_apply, Pi.star_apply]
        using hv
    rw [htr]
    norm_num
  have hvp : IsDensityMatrix (P vp) := hP vp (by simp [vp]; norm_num)
  have hvm : IsDensityMatrix (P vm) := hP vm (by simp [vm]; norm_num)
  have hvi : IsDensityMatrix (P vi) := hP vi (by simp [vi]; norm_num)
  have hvj : IsDensityMatrix (P vj) := hP vj (by simp [vj]; norm_num)
  refine ⟨4, fun _ => (4 : ℝ)⁻¹, ![P vp, P vm, P vi, P vj], ![P vp, P vm, P vj, P vi],
    fun _ => by norm_num, by norm_num,
    fun i => by fin_cases i <;> assumption,
    fun i => by fin_cases i <;> assumption, ?_⟩
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [bellPhi1, P, Matrix.sum_apply, Fin.sum_univ_four, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [vp, vm, vi, vj] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-! ## Open Quantum Problem 5 and its resolution -/

/--
**Open Quantum Problem 5 (Maximally entangled mixed states).**
For any fixed two-qubit spectrum $\lambda_1 \ge \lambda_2 \ge \lambda_3 \ge \lambda_4 \ge 0$
($\sum_i \lambda_i = 1$), the Verstraete–Audenaert–De Bie–De Moor state
$\rho_{\vec{\lambda}} = \lambda_1 \Phi_1 + \lambda_2 |01\rangle\langle 01| + \lambda_3 \Phi_2
+ \lambda_4 |10\rangle\langle 10|$ maximizes the entanglement of formation, the relative entropy of
entanglement, and the negativity over all isospectral two-qubit states [VADD01].

Does $\rho_{\vec{\lambda}}$ maximize *every* entanglement monotone over all isospectral two-qubit
states?

Answered in the **negative** by de Vicente [dV24, Corollary 3] using Vidal's conversion-probability
monotone $E_\lambda(\rho) = P_{\mathrm{LOCC}}(\rho \to \sigma_\lambda)$ [Vi00] for rank-2
spectra $(\lambda, 1 - \lambda, 0, 0)$ with $\lambda \in (2/3, 1)$.
-/
@[category research solved, question, AMS 15 81 94]
theorem maximally_entangled_mixed_states :
    ¬ ∀ (μ₁ μ₂ μ₃ μ₄ : ℝ),
      0 ≤ μ₄ → μ₄ ≤ μ₃ → μ₃ ≤ μ₂ → μ₂ ≤ μ₁ → μ₁ + μ₂ + μ₃ + μ₄ = 1 →
      ∀ (E : Operator (Fin 2 × Fin 2) → ℝ), IsEntanglementMonotone E →
      ∀ (σ : Operator (Fin 2 × Fin 2)),
        IsIsospectral (memsState μ₁ μ₂ μ₃ μ₄) σ →
        E σ ≤ E (memsState μ₁ μ₂ μ₃ μ₄) := by
  sorry

/--
Stronger negative resolution of **Open Quantum Problem 5** ([dV24, Corollaries 2 and 3]):
does there exist, for every two-qubit density matrix $\rho$, *some* isospectral state $\rho_{\max}$
that simultaneously maximizes every entanglement monotone over the isospectral class of $\rho$?

No: for spectrum $(\lambda, 1 - \lambda, 0, 0)$ with $\lambda \in (2/3, 1)$, no single state in
the isospectral class maximizes all entanglement monotones simultaneously.
-/
@[category research solved, question, AMS 15 81 94]
theorem maximally_entangled_mixed_states.variants.no_universal_maximizer :
    ¬ ∀ (ρ : Operator (Fin 2 × Fin 2)), IsDensityMatrix ρ →
      ∃ ρ_max : Operator (Fin 2 × Fin 2), IsIsospectral ρ ρ_max ∧
        ∀ (E : Operator (Fin 2 × Fin 2) → ℝ), IsEntanglementMonotone E →
          ∀ (σ : Operator (Fin 2 × Fin 2)), IsIsospectral ρ σ → E σ ≤ E ρ_max := by
  sorry

/--
**De Vicente [dV24, Theorem 1]:** For every $r \in (2/3, 1)$, there is no non-entangling CPTP map
(and hence no LOCC channel) transforming $\rho_r = r \Phi_1 + (1 - r) |01\rangle\langle 01|$ into
the isospectral Bell-diagonal state $\sigma_r = r \Phi_1 + (1 - r) \Phi_3$.
-/
@[category research solved, AMS 15 81 94]
theorem maximally_entangled_mixed_states.variants.de_vicente_no_ne_conversion
    (r : ℝ) (hr₁ : (2 : ℝ) / 3 < r) (hr₂ : r < 1) :
    ¬ ∃ Λ : SuperOp (Fin 2 × Fin 2), IsNonEntangling Λ ∧ Λ (deVicenteRho r) = deVicenteSigma r := by
  sorry

/--
**De Vicente [dV24, Corollary 2]:** For every $r \in (2/3, 1)$, there is no two-qubit state with
spectrum $(r, 1 - r, 0, 0)$ that can be transformed by non-entangling CPTP maps (or in particular
by LOCC) into every isospectral state.
-/
@[category research solved, AMS 15 81 94]
theorem maximally_entangled_mixed_states.variants.no_non_entangling_universal_state
    (r : ℝ) (hr₁ : (2 : ℝ) / 3 < r) (hr₂ : r < 1) :
    ¬ ∃ ρ_max : Operator (Fin 2 × Fin 2), IsIsospectral (deVicenteRho r) ρ_max ∧
      ∀ σ : Operator (Fin 2 × Fin 2), IsIsospectral (deVicenteRho r) σ →
        ∃ Λ : SuperOp (Fin 2 × Fin 2), IsNonEntangling Λ ∧ Λ ρ_max = σ := by
  sorry

/-! ## Classical positive results for two-qubit MEMS (Verstraete–Audenaert–De Bie–De Moor 2001) -/

/--
**Verstraete, Audenaert, De Bie, and De Moor [VADD01, Theorem 1] (negativity):**
For every ordered two-qubit spectrum $\lambda_1 \ge \lambda_2 \ge \lambda_3 \ge \lambda_4 \ge 0$
($\sum_i \lambda_i = 1$), the MEMS state $\rho_{\vec{\lambda}}$ maximizes the Vidal–Werner
negativity over all isospectral states and attains the closed-form value
$$\mathcal{N}(\rho_{\vec{\lambda}}) = \frac{1}{2}\max\left(0,
  \sqrt{(\lambda_1 - \lambda_3)^2 + (\lambda_2 - \lambda_4)^2} - \lambda_2 - \lambda_4\right).$$
-/
@[category research solved, AMS 15 81 94]
theorem maximally_entangled_mixed_states.variants.verstraete_negativity
    (μ₁ μ₂ μ₃ μ₄ : ℝ)
    (h4 : 0 ≤ μ₄) (h34 : μ₄ ≤ μ₃) (h23 : μ₃ ≤ μ₂) (h12 : μ₂ ≤ μ₁)
    (hsum : μ₁ + μ₂ + μ₃ + μ₄ = 1) :
    negativity (memsState μ₁ μ₂ μ₃ μ₄) =
      max 0 (Real.sqrt ((μ₁ - μ₃) ^ 2 + (μ₂ - μ₄) ^ 2) - μ₂ - μ₄) / 2 ∧
    ∀ σ : Operator (Fin 2 × Fin 2), IsIsospectral (memsState μ₁ μ₂ μ₃ μ₄) σ →
      negativity σ ≤ negativity (memsState μ₁ μ₂ μ₃ μ₄) := by
  sorry

/--
**Verstraete, Audenaert, De Bie, and De Moor [VADD01, Theorem 1] (entanglement of formation):**
For every ordered two-qubit spectrum $\lambda_1 \ge \lambda_2 \ge \lambda_3 \ge \lambda_4 \ge 0$
($\sum_i \lambda_i = 1$), the MEMS state $\rho_{\vec{\lambda}}$ maximizes the entanglement of
formation over all isospectral states (proved earlier for rank $\le 3$ by Ishizaka and Hiroshima
[IH00]).
-/
@[category research solved, AMS 15 81 94]
theorem maximally_entangled_mixed_states.variants.verstraete_entanglement_of_formation
    (μ₁ μ₂ μ₃ μ₄ : ℝ)
    (h4 : 0 ≤ μ₄) (h34 : μ₄ ≤ μ₃) (h23 : μ₃ ≤ μ₂) (h12 : μ₂ ≤ μ₁)
    (hsum : μ₁ + μ₂ + μ₃ + μ₄ = 1) :
    ∀ σ : Operator (Fin 2 × Fin 2), IsIsospectral (memsState μ₁ μ₂ μ₃ μ₄) σ →
      entanglementOfFormation σ ≤ entanglementOfFormation (memsState μ₁ μ₂ μ₃ μ₄) := by
  sorry

/--
**Verstraete, Audenaert, De Bie, and De Moor [VADD01, Theorem 1] (relative entropy of
entanglement):** For every ordered two-qubit spectrum
$\lambda_1 \ge \lambda_2 \ge \lambda_3 \ge \lambda_4 \ge 0$ ($\sum_i \lambda_i = 1$), the MEMS
state $\rho_{\vec{\lambda}}$ maximizes the relative entropy of entanglement over all isospectral
states.
-/
@[category research solved, AMS 15 81 94]
theorem maximally_entangled_mixed_states.variants.verstraete_relative_entropy
    (μ₁ μ₂ μ₃ μ₄ : ℝ)
    (h4 : 0 ≤ μ₄) (h34 : μ₄ ≤ μ₃) (h23 : μ₃ ≤ μ₂) (h12 : μ₂ ≤ μ₁)
    (hsum : μ₁ + μ₂ + μ₃ + μ₄ = 1) :
    ∀ σ : Operator (Fin 2 × Fin 2), IsIsospectral (memsState μ₁ μ₂ μ₃ μ₄) σ →
      relativeEntropyOfEntanglement σ ≤ relativeEntropyOfEntanglement (memsState μ₁ μ₂ μ₃ μ₄) := by
  sorry

/-! ## Variants: weaker spectral constraints, higher dimensions, and remaining open question -/

/--
**Weaker spectral constraint: fixed purity (linear entropy)** ([MJWK01, WNGKMV03]):
For every purity $P \in [1/4, 1]$, does there exist a single two-qubit state of purity
$\operatorname{Tr}(\rho^2) = P$ that simultaneously maximizes both negativity and entanglement of
formation over all two-qubit states of purity $P$?

Answered in the **negative** by Wei et al. [WNGKMV03], who showed that the maximizing mixed state
at fixed linear entropy (or fixed von Neumann entropy) already depends on whether negativity or
entanglement of formation is maximized.
-/
@[category research solved, question, AMS 15 81 94]
theorem maximally_entangled_mixed_states.variants.fixed_purity_measure_dependent :
    ¬ ∀ P : ℝ, (1 : ℝ) / 4 ≤ P → P ≤ 1 →
      ∃ ρ_max : Operator (Fin 2 × Fin 2), IsDensityMatrix ρ_max ∧
        (ρ_max * ρ_max).trace.re = P ∧
        ∀ σ : Operator (Fin 2 × Fin 2), IsDensityMatrix σ → (σ * σ).trace.re = P →
          negativity σ ≤ negativity ρ_max ∧
          entanglementOfFormation σ ≤ entanglementOfFormation ρ_max := by
  sorry

/--
**Higher-dimensional variant of Open Quantum Problem 5:**
For bipartite systems $\mathbb{C}^N \otimes \mathbb{C}^M$ with $N, M \ge 2$, does every fixed
spectrum admit a single isospectral state simultaneously maximizing every entanglement monotone?

Answered in the **negative** by embedding de Vicente's two-qubit rank-2 counterexample [dV24] into
$\mathbb{C}^N \otimes \mathbb{C}^M$.
-/
@[category research solved, question, AMS 15 81 94]
theorem maximally_entangled_mixed_states.variants.higher_dim_no_universal_maximizer :
    ¬ ∀ (N M : ℕ), 2 ≤ N → 2 ≤ M →
      ∀ (ρ : Operator (Fin N × Fin M)), IsDensityMatrix ρ →
        ∃ ρ_max : Operator (Fin N × Fin M), IsIsospectral ρ ρ_max ∧
          ∀ (E : Operator (Fin N × Fin M) → ℝ), IsEntanglementMonotone E →
            ∀ (σ : Operator (Fin N × Fin M)), IsIsospectral ρ σ → E σ ≤ E ρ_max := by
  sorry

/--
**Open follow-up question of de Vicente [dV24] and Camacho–de Vicente [CdV26]:**
Beyond pure states (rank $1$, where $\operatorname{Tr}(\rho^2) = 1$) and absolutely separable
spectra (where every isospectral state is separable), does there exist *any* mixed two-qubit
spectrum ($\operatorname{Tr}(\rho^2) < 1$ and not absolutely separable) that admits an
LOCC-universal maximally entangled mixed state (i.e., an isospectral state convertible by LOCC into
every state with the same spectrum)?

Camacho and de Vicente [CdV26] ruled out all rank-2 and rank-3 two-qubit spectra as well as a
large class of rank-4 spectra, leaving the full rank-4 question open.
-/
@[category research open, question, AMS 15 81 94]
theorem maximally_entangled_mixed_states.variants.exists_mixed_entangled_spectrum_with_locc_mems :
    ∃ (ρ : Operator (Fin 2 × Fin 2)), IsDensityMatrix ρ ∧
      (ρ * ρ).trace.re < 1 ∧
      (∃ σ : Operator (Fin 2 × Fin 2), IsIsospectral ρ σ ∧ ¬ IsSeparable σ) ∧
      ∃ ρ_max : Operator (Fin 2 × Fin 2), IsIsospectral ρ ρ_max ∧
        ∀ σ : Operator (Fin 2 × Fin 2), IsIsospectral ρ σ →
          ∃ Λ : SuperOp (Fin 2 × Fin 2), IsLOCCChannel Λ ∧ Λ ρ_max = σ := by
  sorry

end

end OpenQuantumProblem5
