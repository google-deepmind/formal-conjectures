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
# Open Quantum Problem 20: Reversible entanglement manipulation

**Problem:**
1. Are positive-partial-transpose (PPT) operations sufficient to ensure asymptotically reversible
   interconversion of all (pure and mixed) bipartite entangled states?
2. What is the smallest non-trivial class of operations that permits asymptotically reversible
   interconversion of all bipartite entangled states?

For bipartite pure states, asymptotic entanglement interconversion under local operations and
classical communication (LOCC) is reversible [BBPS96], governed by the entropy of entanglement.
For mixed states, reversibility under LOCC fails in general [VC01]: the distillable entanglement
$E_{d,\mathrm{LOCC}}(\rho)$ can be strictly smaller than the entanglement cost
$E_{c,\mathrm{LOCC}}(\rho)$.

Enlarging the allowed operations to **PPT operations** (completely PPT-preserving channels [Ra01])
restores reversibility for certain mixed states, motivating the first question of Problem 20.
Wang and Duan [WD17] answered this first question in the negative in the bipartite setting,
exhibiting two-qutrit states $\rho$ with $E_{d,\mathrm{PPT}}(\rho) < E_{c,\mathrm{PPT}}(\rho)$
(`reversible_entanglement_manipulation.parts.ppt` and
`reversible_entanglement_manipulation.variants.ppt_two_qutrit`).

Lami and Regula [LR23] proved a much stronger no-go theorem: irreversibility persists under all
**non-entangling** (NE) operations—channels mapping every separable state to a separable state—and
even under **asymptotically non-entangling** operations when generated entanglement is quantified
by the standard (separable) robustness $R_s$ (`variants.non_entangling` and
`variants.approx_non_entangling_standard`).

Brandão and Plenio [BP10] proposed **asymptotically non-entangling operations** quantified by the
global (generalized) robustness $R_g$, claiming that for every bipartite state $\rho$,
$$E_{d,\mathrm{NE},R_g}(\rho) = E_{c,\mathrm{NE},R_g}(\rho) = E_R^\infty(\rho),$$
where $E_R^\infty(\rho) = \lim_{n \to \infty} \frac{1}{n} E_R(\rho^{\otimes n})$ is the
regularized relative entropy of entanglement (in base $2$). Berta et al. [BBGLPRT23] identified a
gap in the proof of the generalized quantum Stein's lemma underlying [BP10], which left Problem 20
open on the Open Quantum Problems site. Subsequently, Hayashi and Yamasaki [HY25] and Lami [La25]
independently proved the generalized quantum Stein's lemma, re-establishing the Brandão–Plenio
reversibility theorem (`reversible_entanglement_manipulation.parts.ane_global`). Together with
[LR23], this settles Problem 20: asymptotically non-entangling operations under $R_g$ yield a
reversible theory of bipartite entanglement, and some entanglement generation is unavoidable.

*References:*
- Open Quantum Problems, Problem 20:
  <https://oqp.iqoqi.oeaw.ac.at/reversible-entanglement-manipulation>
- Formal Conjectures issue #3435:
  <https://github.com/google-deepmind/formal-conjectures/issues/3435>
- [KW05] O. Krüger and R. F. Werner, *Some open problems in quantum information theory*
  (Problem 20), [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166).
- [BBPS96] C. H. Bennett, H. J. Bernstein, S. Popescu and B. Schumacher, *Concentrating partial
  entanglement by local operations*, Phys. Rev. A 53, 2046–2053 (1996),
  [arXiv:quant-ph/9511030](https://arxiv.org/abs/quant-ph/9511030).
- [VC01] G. Vidal and J. I. Cirac, *Irreversibility in asymptotic manipulations of entanglement*,
  Phys. Rev. Lett. 86, 5803–5806 (2001),
  [arXiv:quant-ph/0102036](https://arxiv.org/abs/quant-ph/0102036).
- [Ra01] E. M. Rains, *A semidefinite program for distillable entanglement*, IEEE Trans. Inf.
  Theory 47, 2921–2933 (2001), [arXiv:quant-ph/0008047](https://arxiv.org/abs/quant-ph/0008047).
- [WD17] X. Wang and R. Duan, *Irreversibility of asymptotic entanglement manipulation under
  quantum operations completely preserving positivity of partial transpose*, Phys. Rev. Lett. 119,
  180506 (2017), [arXiv:1606.09421](https://arxiv.org/abs/1606.09421).
- [LR23] L. Lami and B. Regula, *No second law of entanglement manipulation after all*,
  Nature Physics 19, 184–189 (2023), [arXiv:2111.02438](https://arxiv.org/abs/2111.02438).
- [BP10] F. G. S. L. Brandão and M. B. Plenio, *A reversible theory of entanglement and its
  relation to the second law*, Commun. Math. Phys. 295, 829–851 (2010),
  [arXiv:0710.5827](https://arxiv.org/abs/0710.5827).
- [BBGLPRT23] M. Berta, F. G. S. L. Brandão, G. Gour, L. Lami, M. B. Plenio, B. Regula and
  M. Tomamichel, *On a gap in the proof of the generalised quantum Stein's lemma and its
  consequences for the reversibility of quantum resources*, Quantum 7, 1103 (2023),
  [arXiv:2205.02813](https://arxiv.org/abs/2205.02813).
- [HY25] M. Hayashi and H. Yamasaki, *Generalized quantum Stein's lemma and second law of quantum
  resource theories*, Nature Physics 21, 1988 (2025),
  [arXiv:2408.02722](https://arxiv.org/abs/2408.02722).
- [La25] L. Lami, *A solution of the generalised quantum Stein's lemma*, IEEE Trans. Inf. Theory
  71(6), 4454 (2025), [arXiv:2408.06410](https://arxiv.org/abs/2408.06410).
-/

@[expose] public section

open Matrix Filter
open scoped Kronecker ComplexOrder Topology

namespace OpenQuantumProblem20

noncomputable section

variable {A B A' B' I : Type*}

/-- A square complex matrix acting on a finite-dimensional Hilbert space indexed by `I`. -/
abbrev Operator (I : Type*) := Matrix I I ℂ

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix [Fintype I] (ρ : Operator I) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose $X^\Gamma$ on the second tensor factor, given on simple tensors by
$(M \otimes N)^\Gamma = M \otimes N^\intercal$. -/
def partialTranspose (X : Operator (A × B)) : Operator (A × B) :=
  fun i j => X (i.1, j.2) (j.1, i.2)

/-- The partial transpose as a $\mathbb{C}$-linear map on bipartite operators. -/
def partialTransposeLinear : Operator (A × B) →ₗ[ℂ] Operator (A × B) where
  toFun := partialTranspose
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A bipartite operator is PPT if both it and its partial transpose are positive semidefinite. -/
def IsPPT (X : Operator (A × B)) : Prop :=
  X.PosSemidef ∧ (partialTranspose X).PosSemidef

/-- A bipartite state is separable if it is a finite convex combination of product density
matrices. -/
def IsSeparable [Fintype A] [Fintype B] (ρ : Operator (A × B)) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (α : Fin k → Operator A) (β : Fin k → Operator B),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    (∀ i, IsDensityMatrix (α i)) ∧ (∀ i, IsDensityMatrix (β i)) ∧
    ρ = ∑ i, (p i : ℂ) • (α i ⊗ₖ β i)

/-- The $n$-fold bipartite tensor power $\rho^{\otimes n}$, grouping Alice's $n$ subsystems in
`Fin n → A` and Bob's $n$ subsystems in `Fin n → B`. -/
def tensorPow (ρ : Operator (A × B)) (n : ℕ) : Operator ((Fin n → A) × (Fin n → B)) :=
  fun u v => ∏ k : Fin n, ρ (u.1 k, u.2 k) (v.1 k, v.2 k)

/-- The two-qubit maximally entangled Bell state $|\Phi^+\rangle\langle\Phi^+|$, where
$|\Phi^+\rangle = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$ serves as the unit ebit. -/
def bellState : Operator (Fin 2 × Fin 2) :=
  let v : Fin 2 × Fin 2 → ℂ := fun i => if i.1 = i.2 then 1 else 0
  (2 : ℂ)⁻¹ • vecMulVec v (star v)

/-- The trace norm (Schatten $1$-norm) $\|X\|_1 = \operatorname{tr}\sqrt{X^\dagger X}$. -/
def traceNorm [Fintype I] [DecidableEq I] (X : Operator I) : ℝ :=
  (cfc Real.sqrt (Xᴴ * X)).trace.re

/-- The Choi matrix of a linear map $\Phi$, whose $(i,j)$ block is $\Phi(E_{ij})$. -/
def choiMatrix [DecidableEq A] (Φ : Operator A →ₗ[ℂ] Operator B) : Operator (A × B) :=
  fun i j => Φ (Matrix.single i.1 j.1 1) i.2 j.2

/-- A linear map is completely positive if its Choi matrix is positive semidefinite. -/
def IsCompletelyPositive [DecidableEq A] (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  (choiMatrix Φ).PosSemidef

/-- A linear map is trace preserving if $\operatorname{tr}(\Phi(X)) = \operatorname{tr}(X)$ for
all $X$. -/
def IsTracePreserving [Fintype A] [Fintype B] (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  ∀ X, (Φ X).trace = X.trace

/-- A quantum channel is a completely positive trace-preserving (CPTP) linear map. -/
def IsQuantumChannel [Fintype A] [Fintype B] [DecidableEq A]
    (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  IsCompletelyPositive Φ ∧ IsTracePreserving Φ

/-- A bipartite quantum channel $\Lambda$ is a PPT operation (completely PPT-preserving) if
$\Gamma' \circ \Lambda \circ \Gamma$ is completely positive, where $\Gamma, \Gamma'$ are the
input and output partial transposes [Ra01]. -/
def IsPPTOperation [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B]
    (Λ : Operator (A × B) →ₗ[ℂ] Operator (A' × B')) : Prop :=
  IsQuantumChannel Λ ∧
    IsCompletelyPositive ((partialTransposeLinear.comp Λ).comp partialTransposeLinear)

/-- A bipartite quantum channel is non-entangling (NE) if it maps every separable state to a
separable state. -/
def IsNonEntangling [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B]
    (Λ : Operator (A × B) →ₗ[ℂ] Operator (A' × B')) : Prop :=
  IsQuantumChannel Λ ∧ ∀ σ, IsSeparable σ → IsSeparable (Λ σ)

/-- The global (generalized) robustness of entanglement:
$$R_g(\rho) := \inf \left\{\lambda \ge 0 \;\middle|\; \frac{\rho + \lambda \omega}{1 + \lambda}
\text{ is separable for some density matrix } \omega \right\}.$$ -/
def globalRobustness [Fintype A] [Fintype B] (ρ : Operator (A × B)) : ℝ :=
  sInf {l : ℝ | 0 ≤ l ∧ ∃ ω : Operator (A × B), IsDensityMatrix ω ∧
    IsSeparable ((((1 + l)⁻¹ : ℝ) : ℂ) • (ρ + (l : ℂ) • ω))}

/-- The standard (separable) robustness of entanglement:
$$R_s(\rho) := \inf \left\{\lambda \ge 0 \;\middle|\; \frac{\rho + \lambda \omega}{1 + \lambda}
\text{ is separable for some separable state } \omega \right\}.$$ -/
def standardRobustness [Fintype A] [Fintype B] (ρ : Operator (A × B)) : ℝ :=
  sInf {l : ℝ | 0 ≤ l ∧ ∃ ω : Operator (A × B), IsSeparable ω ∧
    IsSeparable ((((1 + l)⁻¹ : ℝ) : ℂ) • (ρ + (l : ℂ) • ω))}

/-- A bipartite quantum channel $\Lambda$ is $(R_g, \delta)$-approximately non-entangling if
$R_g(\Lambda(\sigma)) \le \delta$ for every separable state $\sigma$. -/
def IsApproxNonEntanglingGlobal [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] (δ : ℝ)
    (Λ : Operator (A × B) →ₗ[ℂ] Operator (A' × B')) : Prop :=
  IsQuantumChannel Λ ∧ ∀ σ, IsSeparable σ → globalRobustness (Λ σ) ≤ δ

/-- A bipartite quantum channel $\Lambda$ is $(R_s, \delta)$-approximately non-entangling if
$R_s(\Lambda(\sigma)) \le \delta$ for every separable state $\sigma$. -/
def IsApproxNonEntanglingStandard [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] (δ : ℝ)
    (Λ : Operator (A × B) →ₗ[ℂ] Operator (A' × B')) : Prop :=
  IsQuantumChannel Λ ∧ ∀ σ, IsSeparable σ → standardRobustness (Λ σ) ≤ δ

/-! ### Asymptotic conversion rates, distillable entanglement, and entanglement cost -/

section AsymptoticRates

variable {X Y X' Y' : Type} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
variable [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y']

/-- Rate $r \ge 0$ is achievable for $\rho \to \sigma$ under PPT operations if there exist PPT
channels $\Lambda_n$ with $\|\Lambda_n(\rho^{\otimes n}) - \sigma^{\otimes \lfloor rn\rfloor}\|_1
\to 0$. -/
def IsAchievableRatePPT (ρ : Operator (X × Y)) (σ : Operator (X' × Y')) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ Λ : (n : ℕ) →
      Operator ((Fin n → X) × (Fin n → Y)) →ₗ[ℂ]
        Operator ((Fin ⌊r * n⌋₊ → X') × (Fin ⌊r * n⌋₊ → Y')),
    (∀ n, IsPPTOperation (Λ n)) ∧
    Tendsto (fun n => traceNorm (Λ n (tensorPow ρ n) - tensorPow σ ⌊r * n⌋₊)) atTop (𝓝 0)

/-- Cost $r \ge 0$ is achievable for preparing $\rho$ from $\Phi^+$ under PPT operations if there
exist PPT channels $\Lambda_n$ with
$\|\Lambda_n((\Phi^+)^{\otimes \lceil rn\rceil}) - \rho^{\otimes n}\|_1 \to 0$. -/
def IsAchievableCostPPT (ρ : Operator (X × Y)) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ Λ : (n : ℕ) →
      Operator ((Fin ⌈r * n⌉₊ → Fin 2) × (Fin ⌈r * n⌉₊ → Fin 2)) →ₗ[ℂ]
        Operator ((Fin n → X) × (Fin n → Y)),
    (∀ n, IsPPTOperation (Λ n)) ∧
    Tendsto (fun n => traceNorm (Λ n (tensorPow bellState ⌈r * n⌉₊) - tensorPow ρ n))
      atTop (𝓝 0)

/-- Asymptotic conversion rate $r_{\mathrm{PPT}}(\rho \to \sigma)$ under PPT operations. -/
def asymptoticRatePPT (ρ : Operator (X × Y)) (σ : Operator (X' × Y')) : ℝ :=
  sSup {r : ℝ | IsAchievableRatePPT ρ σ r}

/-- Distillable entanglement $E_{d,\mathrm{PPT}}(\rho) = r_{\mathrm{PPT}}(\rho \to \Phi^+)$. -/
def distillableEntanglementPPT (ρ : Operator (X × Y)) : ℝ :=
  asymptoticRatePPT ρ bellState

/-- Entanglement cost $E_{c,\mathrm{PPT}}(\rho)$ under PPT operations. For entangled states this
equals $r_{\mathrm{PPT}}(\Phi^+ \to \rho)^{-1}$. -/
def entanglementCostPPT (ρ : Operator (X × Y)) : ℝ :=
  sInf {r : ℝ | IsAchievableCostPPT ρ r}

/-- Rate $r \ge 0$ is achievable for $\rho \to \sigma$ under non-entangling (NE) operations. -/
def IsAchievableRateNE (ρ : Operator (X × Y)) (σ : Operator (X' × Y')) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ Λ : (n : ℕ) →
      Operator ((Fin n → X) × (Fin n → Y)) →ₗ[ℂ]
        Operator ((Fin ⌊r * n⌋₊ → X') × (Fin ⌊r * n⌋₊ → Y')),
    (∀ n, IsNonEntangling (Λ n)) ∧
    Tendsto (fun n => traceNorm (Λ n (tensorPow ρ n) - tensorPow σ ⌊r * n⌋₊)) atTop (𝓝 0)

/-- Cost $r \ge 0$ is achievable for preparing $\rho$ from $\Phi^+$ under NE operations. -/
def IsAchievableCostNE (ρ : Operator (X × Y)) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ Λ : (n : ℕ) →
      Operator ((Fin ⌈r * n⌉₊ → Fin 2) × (Fin ⌈r * n⌉₊ → Fin 2)) →ₗ[ℂ]
        Operator ((Fin n → X) × (Fin n → Y)),
    (∀ n, IsNonEntangling (Λ n)) ∧
    Tendsto (fun n => traceNorm (Λ n (tensorPow bellState ⌈r * n⌉₊) - tensorPow ρ n))
      atTop (𝓝 0)

/-- Distillable entanglement $E_{d,\mathrm{NE}}(\rho)$ under non-entangling operations. -/
def distillableEntanglementNE (ρ : Operator (X × Y)) : ℝ :=
  sSup {r : ℝ | IsAchievableRateNE ρ bellState r}

/-- Entanglement cost $E_{c,\mathrm{NE}}(\rho)$ under non-entangling operations. -/
def entanglementCostNE (ρ : Operator (X × Y)) : ℝ :=
  sInf {r : ℝ | IsAchievableCostNE ρ r}

/-- Rate $r \ge 0$ is achievable for $\rho \to \sigma$ under asymptotically non-entangling
operations quantified by the global robustness $R_g$: there exist $\delta_n \to 0$ and
$(R_g, \delta_n)$-approximately non-entangling channels $\Lambda_n$ with
$\|\Lambda_n(\rho^{\otimes n}) - \sigma^{\otimes \lfloor rn\rfloor}\|_1 \to 0$. -/
def IsAchievableRateANEGlobal (ρ : Operator (X × Y)) (σ : Operator (X' × Y')) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ (δ : ℕ → ℝ) (Λ : (n : ℕ) →
      Operator ((Fin n → X) × (Fin n → Y)) →ₗ[ℂ]
        Operator ((Fin ⌊r * n⌋₊ → X') × (Fin ⌊r * n⌋₊ → Y'))),
    Tendsto δ atTop (𝓝 0) ∧
    (∀ n, IsApproxNonEntanglingGlobal (δ n) (Λ n)) ∧
    Tendsto (fun n => traceNorm (Λ n (tensorPow ρ n) - tensorPow σ ⌊r * n⌋₊)) atTop (𝓝 0)

/-- Cost $r \ge 0$ is achievable for preparing $\rho$ from $\Phi^+$ under asymptotically
non-entangling operations quantified by the global robustness $R_g$. -/
def IsAchievableCostANEGlobal (ρ : Operator (X × Y)) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ (δ : ℕ → ℝ) (Λ : (n : ℕ) →
      Operator ((Fin ⌈r * n⌉₊ → Fin 2) × (Fin ⌈r * n⌉₊ → Fin 2)) →ₗ[ℂ]
        Operator ((Fin n → X) × (Fin n → Y))),
    Tendsto δ atTop (𝓝 0) ∧
    (∀ n, IsApproxNonEntanglingGlobal (δ n) (Λ n)) ∧
    Tendsto (fun n => traceNorm (Λ n (tensorPow bellState ⌈r * n⌉₊) - tensorPow ρ n))
      atTop (𝓝 0)

/-- Distillable entanglement $E_{d,\mathrm{NE},R_g}(\rho)$ under asymptotically non-entangling
operations with respect to the global robustness $R_g$. -/
def distillableEntanglementANEGlobal (ρ : Operator (X × Y)) : ℝ :=
  sSup {r : ℝ | IsAchievableRateANEGlobal ρ bellState r}

/-- Entanglement cost $E_{c,\mathrm{NE},R_g}(\rho)$ under asymptotically non-entangling
operations with respect to the global robustness $R_g$. -/
def entanglementCostANEGlobal (ρ : Operator (X × Y)) : ℝ :=
  sInf {r : ℝ | IsAchievableCostANEGlobal ρ r}

/-- Rate $r \ge 0$ is achievable for $\rho \to \sigma$ under asymptotically non-entangling
operations quantified by the standard (separable) robustness $R_s$. -/
def IsAchievableRateANEStandard (ρ : Operator (X × Y)) (σ : Operator (X' × Y')) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ (δ : ℕ → ℝ) (Λ : (n : ℕ) →
      Operator ((Fin n → X) × (Fin n → Y)) →ₗ[ℂ]
        Operator ((Fin ⌊r * n⌋₊ → X') × (Fin ⌊r * n⌋₊ → Y'))),
    Tendsto δ atTop (𝓝 0) ∧
    (∀ n, IsApproxNonEntanglingStandard (δ n) (Λ n)) ∧
    Tendsto (fun n => traceNorm (Λ n (tensorPow ρ n) - tensorPow σ ⌊r * n⌋₊)) atTop (𝓝 0)

/-- Cost $r \ge 0$ is achievable for preparing $\rho$ from $\Phi^+$ under asymptotically
non-entangling operations quantified by the standard (separable) robustness $R_s$. -/
def IsAchievableCostANEStandard (ρ : Operator (X × Y)) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ (δ : ℕ → ℝ) (Λ : (n : ℕ) →
      Operator ((Fin ⌈r * n⌉₊ → Fin 2) × (Fin ⌈r * n⌉₊ → Fin 2)) →ₗ[ℂ]
        Operator ((Fin n → X) × (Fin n → Y))),
    Tendsto δ atTop (𝓝 0) ∧
    (∀ n, IsApproxNonEntanglingStandard (δ n) (Λ n)) ∧
    Tendsto (fun n => traceNorm (Λ n (tensorPow bellState ⌈r * n⌉₊) - tensorPow ρ n))
      atTop (𝓝 0)

/-- Distillable entanglement $E_{d,\mathrm{NE},R_s}(\rho)$ under asymptotically non-entangling
operations with respect to the standard robustness $R_s$. -/
def distillableEntanglementANEStandard (ρ : Operator (X × Y)) : ℝ :=
  sSup {r : ℝ | IsAchievableRateANEStandard ρ bellState r}

/-- Entanglement cost $E_{c,\mathrm{NE},R_s}(\rho)$ under asymptotically non-entangling
operations with respect to the standard robustness $R_s$. -/
def entanglementCostANEStandard (ρ : Operator (X × Y)) : ℝ :=
  sInf {r : ℝ | IsAchievableCostANEStandard ρ r}

end AsymptoticRates

/-! ### Relative entropy of entanglement -/

/-- Base-$2$ logarithm on $\mathbb{R}$, with `log2 0 = 0`, matching the unit ebit $\Phi^+$. -/
def log2 (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

/-- The quantum relative entropy $D(\rho \| \sigma) = \operatorname{tr}(\rho(\log_2 \rho -
\log_2 \sigma))$ in base $2$, evaluated via the functional calculus when
$\operatorname{supp}(\rho) \subseteq \operatorname{supp}(\sigma)$ (equivalently
$\ker(\sigma) \subseteq \ker(\rho)$). -/
def quantumRelativeEntropy [Fintype I] [DecidableEq I] (ρ σ : Operator I) : ℝ :=
  (ρ * (cfc log2 ρ - cfc log2 σ)).trace.re

/-- The relative entropy of entanglement
$E_R(\rho) = \inf \{D(\rho \| \sigma) \mid \sigma \text{ separable},\; \ker\sigma \subseteq
\ker\rho\}$ in base $2$. -/
def relativeEntropyOfEntanglement [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Operator (A × B)) : ℝ :=
  sInf {d : ℝ | ∃ σ : Operator (A × B), IsSeparable σ ∧
    (∀ v : A × B → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) ∧ d = quantumRelativeEntropy ρ σ}

/-- The regularized relative entropy of entanglement
$E_R^\infty(\rho) = \lim_{n \to \infty} \frac{1}{n} E_R(\rho^{\otimes n})$, expressed via the
Fekete subadditivity infimum $\inf_{n \ge 1} \frac{1}{n} E_R(\rho^{\otimes n})$. -/
def regularizedRelativeEntropyOfEntanglement [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (ρ : Operator (A × B)) : ℝ :=
  sInf {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = relativeEntropyOfEntanglement (tensorPow ρ n) / n}

/-! ### Basic API and unit tests -/

@[category API, AMS 15 81]
theorem partialTranspose_involutive : Function.Involutive (@partialTranspose A B) :=
  fun _ => rfl

@[category test, AMS 15 81]
theorem partialTranspose_kronecker (X : Operator A) (Y : Operator B) :
    partialTranspose (X ⊗ₖ Y) = X ⊗ₖ Yᵀ := by
  ext i j
  simp [partialTranspose]

@[category API, AMS 15 81]
theorem partialTranspose_tensorPow (ρ : Operator (A × B)) (n : ℕ) :
    partialTranspose (tensorPow ρ n) = tensorPow (partialTranspose ρ) n :=
  rfl

@[category test, AMS 15 81]
theorem tensorPow_zero (ρ : Operator (A × B)) :
    tensorPow ρ 0 = (1 : Operator ((Fin 0 → A) × (Fin 0 → B))) := by
  ext u v
  have huv : u = v := Subsingleton.elim u v
  subst huv
  simp [tensorPow]

@[category test, AMS 15 81]
theorem tensorPow_one_apply (ρ : Operator (A × B))
    (u v : (Fin 1 → A) × (Fin 1 → B)) :
    tensorPow ρ 1 u v = ρ (u.1 0, u.2 0) (v.1 0, v.2 0) := by
  simp [tensorPow]

@[category test, AMS 15 81]
theorem isSeparable_kronecker [Fintype A] [Fintype B] {X : Operator A} {Y : Operator B}
    (hX : IsDensityMatrix X) (hY : IsDensityMatrix Y) : IsSeparable (X ⊗ₖ Y) :=
  ⟨1, fun _ => 1, fun _ => X, fun _ => Y, by simp, by simp, fun _ => hX, fun _ => hY, by simp⟩

@[category API, AMS 15 81]
theorem IsSeparable.isPPT [Fintype A] [Fintype B] {ρ : Operator (A × B)}
    (h : IsSeparable ρ) : IsPPT ρ := by
  obtain ⟨k, p, α, β, hp, _, hα, hβ, rfl⟩ := h
  constructor
  · exact posSemidef_sum _ fun i _ =>
      ((hα i).1.kronecker (hβ i).1).smul (Complex.zero_le_real.mpr (hp i))
  · have ht : partialTranspose (∑ i, (p i : ℂ) • (α i ⊗ₖ β i)) =
        ∑ i, (p i : ℂ) • (α i ⊗ₖ (β i)ᵀ) := by
      ext i j
      simp [partialTranspose, Matrix.sum_apply]
    rw [ht]
    exact posSemidef_sum _ fun i _ =>
      ((hα i).1.kronecker (hβ i).1.transpose).smul (Complex.zero_le_real.mpr (hp i))

@[category API, AMS 15 81]
theorem IsSeparable.isDensityMatrix [Fintype A] [Fintype B] {ρ : Operator (A × B)}
    (h : IsSeparable ρ) : IsDensityMatrix ρ := by
  refine ⟨h.isPPT.1, ?_⟩
  obtain ⟨k, p, α, β, _, hsum, hα, hβ, rfl⟩ := h
  simpa [trace_sum, trace_smul, trace_kronecker, (hα _).2, (hβ _).2] using
    congrArg Complex.ofReal hsum

@[category test, AMS 15 81]
theorem isDensityMatrix_bellState : IsDensityMatrix bellState := by
  constructor
  · exact (posSemidef_vecMulVec_self_star _).smul
      (by norm_num [Complex.nonneg_iff] : 0 ≤ (2 : ℂ)⁻¹)
  · norm_num [bellState, trace, diag, Fintype.sum_prod_type, Fin.sum_univ_two, vecMulVec]

@[category test, AMS 15 81]
theorem not_isPPT_bellState : ¬ IsPPT bellState := by
  intro h
  let v : Fin 2 × Fin 2 → ℂ := fun i => if i = (0, 1) then 1 else if i = (1, 0) then -1 else 0
  have hv := h.2.re_dotProduct_nonneg v
  norm_num [bellState, partialTranspose, dotProduct, mulVec, Fintype.sum_prod_type,
    Fin.sum_univ_two, vecMulVec, v] at hv

@[category test, AMS 15 81]
theorem not_isSeparable_bellState : ¬ IsSeparable bellState :=
  fun h => not_isPPT_bellState h.isPPT

@[category test, AMS 15 47 81]
theorem traceNorm_zero [Fintype I] [DecidableEq I] : traceNorm (0 : Operator I) = 0 := by
  simp [traceNorm]

@[category test, AMS 15 47 81]
theorem traceNorm_sub_self [Fintype I] [DecidableEq I] (X : Operator I) :
    traceNorm (X - X) = 0 := by
  simp [traceNorm]

open scoped MatrixOrder in
@[category API, AMS 15 47 81]
theorem traceNorm_nonneg [Fintype I] [DecidableEq I] (X : Operator I) :
    0 ≤ traceNorm X := by
  have hpsd : (cfc Real.sqrt (Xᴴ * X)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ => Real.sqrt_nonneg x)
  exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1

@[category API, AMS 15 47 81]
theorem isCompletelyPositive_id [DecidableEq A] :
    IsCompletelyPositive (LinearMap.id : Operator A →ₗ[ℂ] Operator A) := by
  have h : choiMatrix (LinearMap.id : Operator A →ₗ[ℂ] Operator A) =
      vecMulVec (fun i : A × A => if i.1 = i.2 then (1 : ℂ) else 0)
        (star (fun i : A × A => if i.1 = i.2 then (1 : ℂ) else 0)) := by
    ext ⟨i, u⟩ ⟨j, v⟩
    by_cases h1 : i = u <;> by_cases h2 : j = v <;>
      simp [choiMatrix, vecMulVec, Matrix.single, h1, h2]
  rw [IsCompletelyPositive, h]
  exact posSemidef_vecMulVec_self_star _

@[category API, AMS 15 47 81]
theorem isQuantumChannel_id [Fintype A] [DecidableEq A] :
    IsQuantumChannel (LinearMap.id : Operator A →ₗ[ℂ] Operator A) :=
  ⟨isCompletelyPositive_id, fun _ => rfl⟩

@[category API, AMS 15 47 81]
theorem isPPTOperation_id [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    IsPPTOperation (LinearMap.id : Operator (A × B) →ₗ[ℂ] Operator (A × B)) := by
  refine ⟨isQuantumChannel_id, ?_⟩
  have h :
      (partialTransposeLinear.comp (LinearMap.id : Operator (A × B) →ₗ[ℂ] Operator (A × B))).comp
        partialTransposeLinear = LinearMap.id := by
    ext X i j
    rfl
  rw [h]
  exact isCompletelyPositive_id

@[category API, AMS 15 47 81]
theorem isNonEntangling_id [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    IsNonEntangling (LinearMap.id : Operator (A × B) →ₗ[ℂ] Operator (A × B)) :=
  ⟨isQuantumChannel_id, fun _ h => h⟩

@[category API, AMS 15 81 94]
theorem globalRobustness_nonneg [Fintype A] [Fintype B] (ρ : Operator (A × B)) :
    0 ≤ globalRobustness ρ :=
  Real.sInf_nonneg fun _ hl => hl.1

@[category API, AMS 15 81 94]
theorem standardRobustness_nonneg [Fintype A] [Fintype B] (ρ : Operator (A × B)) :
    0 ≤ standardRobustness ρ :=
  Real.sInf_nonneg fun _ hl => hl.1

@[category API, AMS 15 81 94]
theorem globalRobustness_eq_zero_of_isSeparable [Fintype A] [Fintype B]
    {ρ : Operator (A × B)} (hρ : IsSeparable ρ) : globalRobustness ρ = 0 := by
  apply le_antisymm _ (globalRobustness_nonneg ρ)
  refine csInf_le ⟨0, fun _ hl => hl.1⟩ ⟨le_rfl, ρ, hρ.isDensityMatrix, ?_⟩
  simpa using hρ

@[category API, AMS 15 81 94]
theorem standardRobustness_eq_zero_of_isSeparable [Fintype A] [Fintype B]
    {ρ : Operator (A × B)} (hρ : IsSeparable ρ) : standardRobustness ρ = 0 := by
  apply le_antisymm _ (standardRobustness_nonneg ρ)
  refine csInf_le ⟨0, fun _ hl => hl.1⟩ ⟨le_rfl, ρ, hρ, ?_⟩
  simpa using hρ

@[category API, AMS 15 81 94]
theorem IsNonEntangling.toApproxGlobal [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] {Λ : Operator (A × B) →ₗ[ℂ] Operator (A' × B')}
    {δ : ℝ} (hδ : 0 ≤ δ) (hΛ : IsNonEntangling Λ) : IsApproxNonEntanglingGlobal δ Λ :=
  ⟨hΛ.1, fun σ hσ => by rw [globalRobustness_eq_zero_of_isSeparable (hΛ.2 σ hσ)]; exact hδ⟩

@[category API, AMS 15 81 94]
theorem IsNonEntangling.toApproxStandard [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] {Λ : Operator (A × B) →ₗ[ℂ] Operator (A' × B')}
    {δ : ℝ} (hδ : 0 ≤ δ) (hΛ : IsNonEntangling Λ) : IsApproxNonEntanglingStandard δ Λ :=
  ⟨hΛ.1, fun σ hσ => by rw [standardRobustness_eq_zero_of_isSeparable (hΛ.2 σ hσ)]; exact hδ⟩

@[category API, AMS 15 81 94]
theorem IsApproxNonEntanglingGlobal.mono [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] {Λ : Operator (A × B) →ₗ[ℂ] Operator (A' × B')}
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hΛ : IsApproxNonEntanglingGlobal δ₁ Λ) :
    IsApproxNonEntanglingGlobal δ₂ Λ :=
  ⟨hΛ.1, fun σ hσ => (hΛ.2 σ hσ).trans hδ⟩

@[category API, AMS 15 81 94]
theorem IsApproxNonEntanglingStandard.mono [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] {Λ : Operator (A × B) →ₗ[ℂ] Operator (A' × B')}
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hΛ : IsApproxNonEntanglingStandard δ₁ Λ) :
    IsApproxNonEntanglingStandard δ₂ Λ :=
  ⟨hΛ.1, fun σ hσ => (hΛ.2 σ hσ).trans hδ⟩

@[category test, AMS 15 81 94]
theorem quantumRelativeEntropy_self [Fintype I] [DecidableEq I] (ρ : Operator I) :
    quantumRelativeEntropy ρ ρ = 0 := by
  simp [quantumRelativeEntropy]

@[category API, AMS 15 81 94]
theorem IsAchievableRateNE.toANEGlobal {X Y X' Y' : Type}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y']
    {ρ : Operator (X × Y)} {σ : Operator (X' × Y')} {r : ℝ}
    (h : IsAchievableRateNE ρ σ r) : IsAchievableRateANEGlobal ρ σ r := by
  obtain ⟨hr, Λ, hΛ, ht⟩ := h
  exact ⟨hr, fun _ => 0, Λ, tendsto_const_nhds, fun n => (hΛ n).toApproxGlobal le_rfl, ht⟩

@[category API, AMS 15 81 94]
theorem IsAchievableRateNE.toANEStandard {X Y X' Y' : Type}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y']
    {ρ : Operator (X × Y)} {σ : Operator (X' × Y')} {r : ℝ}
    (h : IsAchievableRateNE ρ σ r) : IsAchievableRateANEStandard ρ σ r := by
  obtain ⟨hr, Λ, hΛ, ht⟩ := h
  exact ⟨hr, fun _ => 0, Λ, tendsto_const_nhds, fun n => (hΛ n).toApproxStandard le_rfl, ht⟩

@[category API, AMS 15 81 94]
theorem distillableEntanglementPPT_nonneg {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (ρ : Operator (X × Y)) :
    0 ≤ distillableEntanglementPPT ρ :=
  Real.sSup_nonneg fun _ hr => hr.1

@[category API, AMS 15 81 94]
theorem entanglementCostPPT_nonneg {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (ρ : Operator (X × Y)) :
    0 ≤ entanglementCostPPT ρ :=
  Real.sInf_nonneg fun _ hr => hr.1

@[category API, AMS 15 81 94]
theorem distillableEntanglementNE_nonneg {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (ρ : Operator (X × Y)) :
    0 ≤ distillableEntanglementNE ρ :=
  Real.sSup_nonneg fun _ hr => hr.1

@[category API, AMS 15 81 94]
theorem entanglementCostNE_nonneg {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (ρ : Operator (X × Y)) :
    0 ≤ entanglementCostNE ρ :=
  Real.sInf_nonneg fun _ hr => hr.1

@[category API, AMS 15 81 94]
theorem distillableEntanglementANEGlobal_nonneg {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (ρ : Operator (X × Y)) :
    0 ≤ distillableEntanglementANEGlobal ρ :=
  Real.sSup_nonneg fun _ hr => hr.1

@[category API, AMS 15 81 94]
theorem entanglementCostANEGlobal_nonneg {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (ρ : Operator (X × Y)) :
    0 ≤ entanglementCostANEGlobal ρ :=
  Real.sInf_nonneg fun _ hr => hr.1

@[category API, AMS 15 81 94]
theorem distillableEntanglementANEStandard_nonneg {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (ρ : Operator (X × Y)) :
    0 ≤ distillableEntanglementANEStandard ρ :=
  Real.sSup_nonneg fun _ hr => hr.1

@[category API, AMS 15 81 94]
theorem entanglementCostANEStandard_nonneg {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (ρ : Operator (X × Y)) :
    0 ≤ entanglementCostANEStandard ρ :=
  Real.sInf_nonneg fun _ hr => hr.1

/-! ### Main theorems for Open Quantum Problem 20 -/

/--
Wang and Duan [WD17, Theorem 1]: there exists a two-qutrit density matrix $\rho$ whose
PPT-distillable entanglement is strictly smaller than its PPT entanglement cost.
-/
@[category research solved, AMS 15 47 81 94]
theorem reversible_entanglement_manipulation.variants.ppt_two_qutrit :
    ∃ ρ : Operator (Fin 3 × Fin 3), IsDensityMatrix ρ ∧
      distillableEntanglementPPT ρ < entanglementCostPPT ρ := by
  sorry

/--
**Open Quantum Problem 20, first question (PPT operations).** Are PPT operations sufficient to
ensure asymptotically reversible interconversion of all bipartite entangled states?

No. Wang and Duan [WD17] exhibited two-qutrit states with
$E_{d,\mathrm{PPT}}(\rho) < E_{c,\mathrm{PPT}}(\rho)$.
-/
@[category research solved, question, AMS 15 47 81 94]
theorem reversible_entanglement_manipulation.parts.ppt :
    ¬ ∀ (dA dB : ℕ) [NeZero dA] [NeZero dB] (ρ : Operator (Fin dA × Fin dB)),
      IsDensityMatrix ρ →
      distillableEntanglementPPT ρ = entanglementCostPPT ρ := by
  intro h
  obtain ⟨ρ, hρ, hlt⟩ := reversible_entanglement_manipulation.variants.ppt_two_qutrit
  exact hlt.ne (h 3 3 ρ hρ)

/--
Lami and Regula [LR23, Theorem 1]: bipartite entanglement manipulation remains irreversible under
all strictly non-entangling (NE) operations. In particular, there exists a two-qutrit state with
$E_{d,\mathrm{NE}}(\rho) < E_{c,\mathrm{NE}}(\rho)$.
-/
@[category research solved, AMS 15 47 81 94]
theorem reversible_entanglement_manipulation.variants.non_entangling :
    ∃ ρ : Operator (Fin 3 × Fin 3), IsDensityMatrix ρ ∧
      distillableEntanglementNE ρ < entanglementCostNE ρ := by
  sorry

/--
Lami and Regula [LR23]: irreversibility persists even under asymptotically non-entangling
operations when generated entanglement is measured by the standard (separable) robustness $R_s$,
with $E_{d,\mathrm{NE},R_s}(\rho) < E_{c,\mathrm{NE},R_s}(\rho)$ for a two-qutrit state.
-/
@[category research solved, AMS 15 47 81 94]
theorem reversible_entanglement_manipulation.variants.approx_non_entangling_standard :
    ∃ ρ : Operator (Fin 3 × Fin 3), IsDensityMatrix ρ ∧
      distillableEntanglementANEStandard ρ < entanglementCostANEStandard ρ := by
  sorry

/--
**Open Quantum Problem 20, asymptotically non-entangling operations under global robustness.**
Under asymptotically non-entangling operations with vanishing entanglement generation measured by
the global (generalized) robustness $R_g$, both the distillable entanglement and the entanglement
cost of every bipartite state equal its regularized relative entropy of entanglement
$E_R^\infty(\rho)$ [BP10, HY25, La25].

Together with the no-go theorem of Lami and Regula [LR23], this resolves the second question of
Problem 20: entanglement manipulation becomes asymptotically reversible under $(R_g, \delta_n)$-NE
operations with $\delta_n \to 0$, and no class of strictly non-entangling operations suffices.
-/
@[category research solved, AMS 15 47 81 94]
theorem reversible_entanglement_manipulation.parts.ane_global
    (dA dB : ℕ) [NeZero dA] [NeZero dB] (ρ : Operator (Fin dA × Fin dB))
    (hρ : IsDensityMatrix ρ) :
    distillableEntanglementANEGlobal ρ = regularizedRelativeEntropyOfEntanglement ρ ∧
    entanglementCostANEGlobal ρ = regularizedRelativeEntropyOfEntanglement ρ := by
  sorry

/--
Asymptotic reversibility of bipartite entanglement manipulation under global-robustness
asymptotically non-entangling operations: $E_{d,\mathrm{NE},R_g}(\rho) =
E_{c,\mathrm{NE},R_g}(\rho)$ for every bipartite state $\rho$ [BP10, HY25, La25].
-/
@[category research solved, AMS 15 47 81 94]
theorem reversible_entanglement_manipulation.variants.ane_global_reversible
    (dA dB : ℕ) [NeZero dA] [NeZero dB] (ρ : Operator (Fin dA × Fin dB))
    (hρ : IsDensityMatrix ρ) :
    distillableEntanglementANEGlobal ρ = entanglementCostANEGlobal ρ := by
  obtain ⟨hd, hc⟩ := reversible_entanglement_manipulation.parts.ane_global dA dB ρ hρ
  exact hd.trans hc.symm

end

end OpenQuantumProblem20
