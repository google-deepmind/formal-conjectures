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
# Open Quantum Problem 46: Thermodynamic implementation of Gibbs-preserving maps

**Problem:** Determine the minimal resources required to implement a general Gibbs-preserving map
in a one-shot thermodynamic framework whose free operations can reasonably be implemented
physically (for instance, thermal operations).

Fix a finite-dimensional quantum system $S$ with Hermitian Hamiltonian $H_S$ and inverse
temperature $\beta \ge 0$. Its thermal (Gibbs) state is
$$\gamma_S = \frac{e^{-\beta H_S}}{\operatorname{Tr}(e^{-\beta H_S})}.$$
A *Gibbs-preserving map* is a completely positive, trace-preserving (CPTP) linear map $\Phi$ on
operators of $S$ satisfying $\Phi(\gamma_S) = \gamma_S$ [Ja00, FOR15]. A *thermal operation* is a
channel of the form
$$\mathcal{T}(\rho) = \operatorname{Tr}_B \bigl[ U (\rho \otimes \gamma_B) U^\dagger \bigr],$$
where $B$ is a finite-dimensional heat bath with Hamiltonian $H_B$ initialized in its Gibbs state
$\gamma_B$ at the same inverse temperature $\beta$, and $U$ is an energy-conserving unitary
satisfying $[U, H_S \otimes I_B + I_S \otimes H_B] = 0$ [Ja00, Br13, HO13].

Every thermal operation is Gibbs-preserving and time-covariant (it commutes with the free
evolution $\rho \mapsto e^{-it H_S} \rho e^{it H_S}$ for all $t \in \mathbb{R}$); see
`IsThermalOperation.isGibbsPreserving` and `IsThermalOperation.isTimeCovariant`. In the classical
(energy-diagonal) regime, state transitions achievable by Gibbs-preserving maps coincide with those
in the closure of thermal operations, governed by thermomajorization [Ja00, HO13, FOR15]. In the
quantum regime, however, Faist, Oppenheim, and Renner [FOR15] showed that Gibbs-preserving maps
strictly outperform thermal operations: even on a single qubit ($d = 2$) with a nondegenerate
Hamiltonian, there exists a Gibbs-preserving map that creates coherence in the energy eigenbasis
and therefore cannot be a thermal operation.

When $H_S = 0$, the Gibbs state is maximally mixed, Gibbs-preserving maps are precisely unital
channels, and thermal operations with trivial bath Hamiltonian reduce to noisy operations [HHO03].
Unital channels strictly contain noisy operations [LS93, HM11], yet any unital channel can be
$\varepsilon$-approximately implemented in one shot by a noisy operation consuming work scaling
independently of the system dimension [Fa15].

For a general Hamiltonian $H_S$, implementing a non-thermal Gibbs-preserving map $\Phi$ via a
thermal operation on $S \otimes A$ aided by an auxiliary resource state $\omega_A$ (providing
coherence, a time reference / clock [BRS07, WSO19, Ma20], and/or thermodynamic work) raises the
central open resource-theoretic question of Problem 46: characterize the minimal one-shot
resources needed to realize $\Phi$ to diamond-norm accuracy $\varepsilon$. Tajima and Takagi [TT25]
proved that exact ($\varepsilon = 0$) implementation is impossible in general with any finite
coherence resource, while Faist, Berta, and Brandão [FBB21] obtained work-cost expressions for
time-covariant processes. Determining the minimal one-shot auxiliary resources (such as minimal
auxiliary Hilbert-space dimension) for $\varepsilon$-approximate implementation of an arbitrary
Gibbs-preserving map remains open.

*References:*
- Open Quantum Problems, Problem 46:
  <https://oqp.iqoqi.oeaw.ac.at/thermodynamic-implementation-of-gibbs-preserving-maps>
- Formal Conjectures issue #3463:
  <https://github.com/google-deepmind/formal-conjectures/issues/3463>
- [Ja00] D. Janzing, P. Wocjan, R. Zeier, R. Geiss, and T. Beth,
  *Thermodynamic cost of reliability and low temperatures: tightening Landauer's principle and
  the Second Law*, Int. J. Theor. Phys. 39, 2717–2753 (2000),
  [arXiv:quant-ph/0002048](https://arxiv.org/abs/quant-ph/0002048).
- [HHO03] M. Horodecki, P. Horodecki, and J. Oppenheim,
  *Reversible transformations from pure to mixed states and the unique measure of information*,
  Phys. Rev. A 67, 062104 (2003),
  [arXiv:quant-ph/0212019](https://arxiv.org/abs/quant-ph/0212019).
- [BRS07] S. D. Bartlett, T. Rudolph, and R. W. Spekkens,
  *Reference frames, superselection rules, and quantum information*,
  Rev. Mod. Phys. 79, 555–609 (2007),
  [arXiv:quant-ph/0610030](https://arxiv.org/abs/quant-ph/0610030).
- [HM11] U. Haagerup and M. Musat,
  *Factorization and dilation problems for completely positive maps on von Neumann algebras*,
  Commun. Math. Phys. 303, 555–594 (2011),
  [arXiv:1009.0778](https://arxiv.org/abs/1009.0778).
- [Br13] F. G. S. L. Brandão, M. Horodecki, J. Oppenheim, J. M. Renes, and R. W. Spekkens,
  *Resource theory of quantum states out of thermal equilibrium*,
  Phys. Rev. Lett. 111, 250404 (2013),
  [arXiv:1111.3882](https://arxiv.org/abs/1111.3882).
- [HO13] M. Horodecki and J. Oppenheim,
  *Fundamental limitations for quantum and nanoscale thermodynamics*,
  Nat. Commun. 4, 2059 (2013),
  [arXiv:1111.3834](https://arxiv.org/abs/1111.3834).
- [LS93] L. J. Landau and R. F. Streater,
  *On Birkhoff's theorem for doubly stochastic completely positive maps of matrix algebras*,
  Linear Algebra Appl. 193, 107–127 (1993).
- [Fa15] P. Faist, F. Dupuis, J. Oppenheim, and R. Renner,
  *The minimal work cost of information processing*,
  Nat. Commun. 6, 7669 (2015),
  [arXiv:1211.1037](https://arxiv.org/abs/1211.1037).
- [FOR15] P. Faist, J. Oppenheim, and R. Renner,
  *Gibbs-preserving maps outperform thermal operations in the quantum regime*,
  New J. Phys. 17, 043003 (2015),
  [arXiv:1406.3618](https://arxiv.org/abs/1406.3618).
- [WSO19] M. P. Woods, R. Silva, and J. Oppenheim,
  *Autonomous quantum machines and finite-sized clocks*,
  Ann. Henri Poincaré 20, 125–218 (2019),
  [arXiv:1607.04591](https://arxiv.org/abs/1607.04591).
- [Ma20] I. Marvian,
  *Coherence distillation machines are impossible in quantum thermodynamics*,
  Nat. Commun. 11, 25 (2020),
  [arXiv:1805.01989](https://arxiv.org/abs/1805.01989).
- [FBB21] P. Faist, M. Berta, and F. G. S. L. Brandão,
  *Thermodynamic implementations of quantum processes*,
  Commun. Math. Phys. 384, 1709–1750 (2021),
  [arXiv:1911.05563](https://arxiv.org/abs/1911.05563).
- [TT25] H. Tajima and R. Takagi,
  *Gibbs-preserving operations requiring infinite amount of quantum coherence*,
  Phys. Rev. Lett. 134, 170201 (2025),
  [arXiv:2404.03479](https://arxiv.org/abs/2404.03479).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem46

noncomputable section

section BasicDefinitions

variable {n m : Type*}

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial trace $\operatorname{Tr}_B$ over the second tensor factor. -/
def partialTraceRight [Fintype m] (X : Matrix (n × m) (n × m) ℂ) : Matrix n n ℂ :=
  fun i j => ∑ b, X (i, b) (j, b)

/-- The partial trace $\operatorname{Tr}_S$ over the first tensor factor. -/
def partialTraceLeft [Fintype n] (X : Matrix (n × m) (n × m) ℂ) : Matrix m m ℂ :=
  fun a b => ∑ s, X (s, a) (s, b)

/-- The Choi matrix of a linear map $\Phi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$, whose
$(i, j)$-block is $\Phi(E_{ij})$. -/
def choiMatrix [DecidableEq n] (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    Matrix (n × m) (n × m) ℂ :=
  fun i j => Φ (Matrix.single i.1 j.1 1) i.2 j.2

/-- A linear map between matrix algebras is completely positive iff its Choi matrix is positive
semidefinite. -/
def IsCompletelyPositive [DecidableEq n] (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop :=
  (choiMatrix Φ).PosSemidef

/-- A linear map between matrix algebras is trace-preserving iff $\operatorname{Tr}(\Phi(X)) =
\operatorname{Tr}(X)$ for all $X$. -/
def IsTracePreserving [Fintype n] [Fintype m] (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop :=
  ∀ X, (Φ X).trace = X.trace

/-- A quantum channel is a completely positive, trace-preserving (CPTP) linear map. -/
def IsQuantumChannel [Fintype n] [Fintype m] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop :=
  IsCompletelyPositive Φ ∧ IsTracePreserving Φ

/-- The trace norm $\|X\|_1 = \operatorname{Tr}(\sqrt{X^\dagger X})$. -/
def traceNorm [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : ℝ :=
  (cfc Real.sqrt (star X * X)).trace.re

/-- The tensor extension $\Phi \otimes \mathrm{id}_m$ of a linear map
$\Phi : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ acting on $M_{n \times m}(\mathbb{C})$. -/
def tensorId (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (n × m) (n × m) ℂ →ₗ[ℂ] Matrix (n × m) (n × m) ℂ where
  toFun X := Matrix.of fun i j => Φ (Matrix.of fun r s => X (r, i.2) (s, j.2)) i.1 j.1
  map_add' X Y := by
    ext i j
    have h : (Matrix.of fun r s => (X + Y) (r, i.2) (s, j.2)) =
        (Matrix.of fun r s => X (r, i.2) (s, j.2)) +
          (Matrix.of fun r s => Y (r, i.2) (s, j.2)) := by
      ext r s; rfl
    change Φ (Matrix.of fun r s => (X + Y) (r, i.2) (s, j.2)) i.1 j.1 =
      Φ (Matrix.of fun r s => X (r, i.2) (s, j.2)) i.1 j.1 +
        Φ (Matrix.of fun r s => Y (r, i.2) (s, j.2)) i.1 j.1
    rw [h, map_add]
    rfl
  map_smul' c X := by
    ext i j
    have h : (Matrix.of fun r s => (c • X) (r, i.2) (s, j.2)) =
        c • (Matrix.of fun r s => X (r, i.2) (s, j.2)) := by
      ext r s; rfl
    change Φ (Matrix.of fun r s => (c • X) (r, i.2) (s, j.2)) i.1 j.1 =
      c * Φ (Matrix.of fun r s => X (r, i.2) (s, j.2)) i.1 j.1
    rw [h, map_smul]
    rfl

/-- The unnormalized Gibbs operator $e^{-\beta H}$, defined via the continuous functional calculus
for $\exp$. -/
def gibbsUnnormalized [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (β : ℝ) : Matrix n n ℂ :=
  cfc Real.exp ((-β) • H)

/-- The Gibbs (thermal) state $\gamma(H, \beta) = e^{-\beta H} / \operatorname{Tr}(e^{-\beta H})$
at inverse temperature $\beta$. -/
def gibbsState [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (β : ℝ) : Matrix n n ℂ :=
  ((gibbsUnnormalized H β).trace)⁻¹ • gibbsUnnormalized H β

/-- The non-interacting joint Hamiltonian $H_S \otimes I_B + I_S \otimes H_B$. -/
def totalHamiltonian [DecidableEq n] [DecidableEq m]
    (H_S : Matrix n n ℂ) (H_B : Matrix m m ℂ) : Matrix (n × m) (n × m) ℂ :=
  H_S ⊗ₖ (1 : Matrix m m ℂ) + (1 : Matrix n n ℂ) ⊗ₖ H_B

/-- The unitary time evolution operator $e^{-it H} = \cos(tH) - i\sin(tH)$ generated by a
Hermitian Hamiltonian $H$, defined via the real continuous functional calculus. -/
def timeEvolution [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => Real.cos (t * x)) H - Complex.I • cfc (fun x : ℝ => Real.sin (t * x)) H

/-- A channel $\Phi$ is *Gibbs-preserving* with respect to $(H, \beta)$ if it is a quantum channel
leaving the Gibbs state $\gamma(H, \beta)$ fixed. -/
def IsGibbsPreserving [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (β : ℝ)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  IsQuantumChannel Φ ∧ Φ (gibbsState H β) = gibbsState H β

/-- A channel $\Phi$ is *time-covariant* with respect to a Hamiltonian $H$ if it commutes with
unitary time evolution $\rho \mapsto e^{-it H} \rho e^{it H}$ for all $t \in \mathbb{R}$. -/
def IsTimeCovariant [Fintype n] [DecidableEq n] (H : Matrix n n ℂ)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ (t : ℝ) (ρ : Matrix n n ℂ),
    Φ (timeEvolution H t * ρ * star (timeEvolution H t)) =
      timeEvolution H t * Φ ρ * star (timeEvolution H t)

/-- A channel $\Phi$ is a *thermal operation* with respect to $(H_S, \beta)$ if there exist a
nonempty finite-dimensional bath $B$ with Hermitian Hamiltonian $H_B$ and a global unitary $U$
commuting with $H_S \otimes I_B + I_S \otimes H_B$ such that
$\Phi(\rho) = \operatorname{Tr}_B [U (\rho \otimes \gamma_B) U^\dagger]$ for all $\rho$. -/
def IsThermalOperation [Fintype n] [DecidableEq n] (H_S : Matrix n n ℂ) (β : ℝ)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∃ (k : ℕ) (H_B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ), H_B.IsHermitian ∧
    ∃ U ∈ Matrix.unitaryGroup (n × Fin (k + 1)) ℂ,
      Commute U (totalHamiltonian H_S H_B) ∧
      ∀ ρ, Φ ρ = partialTraceRight (U * (ρ ⊗ₖ gibbsState H_B β) * star U)

/-- A channel $\Phi$ is a *noisy operation* (the trivial-Hamiltonian analogue of a thermal
operation) if $\Phi(\rho) = \operatorname{Tr}_B [U (\rho \otimes I_B / d_B) U^\dagger]$ for some
nonempty finite-dimensional ancilla $B$ and global unitary $U$. -/
def IsNoisyOperation [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∃ (k : ℕ) (U : Matrix (n × Fin (k + 1)) (n × Fin (k + 1)) ℂ),
    U ∈ Matrix.unitaryGroup (n × Fin (k + 1)) ℂ ∧
    ∀ ρ, Φ ρ = partialTraceRight
      (U * (ρ ⊗ₖ (((k + 1 : ℂ)⁻¹ : ℂ) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))) * star U)

/-- The effective channel $\rho \mapsto \operatorname{Tr}_A[\Psi(\rho \otimes \omega_A)]$ induced
by a joint map $\Psi$ on $S \otimes A$ and an auxiliary input state $\omega_A$. -/
def reduceWithAncilla [Fintype m]
    (Ψ : Matrix (n × m) (n × m) ℂ →ₗ[ℂ] Matrix (n × m) (n × m) ℂ)
    (ω_A : Matrix m m ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun ρ := partialTraceRight (Ψ (ρ ⊗ₖ ω_A))
  map_add' ρ σ := by
    ext i j
    simp [partialTraceRight, Matrix.add_kronecker, Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext i j
    simp [partialTraceRight, Matrix.smul_kronecker, Finset.mul_sum]

/-- A channel $\Phi$ is a *catalytic thermal operation* with respect to $(H_S, \beta)$ if there
exist a finite-dimensional catalyst $C$ with Hermitian Hamiltonian $H_C$, a catalyst state
$\sigma_C$, and a thermal operation $\Psi$ on $S \otimes C$ such that for every input density
matrix $\rho$, $\Psi(\rho \otimes \sigma_C)$ has marginals $\Phi(\rho)$ on $S$ and $\sigma_C$
on $C$. -/
def IsCatalyticThermalOperation [Fintype n] [DecidableEq n] (H_S : Matrix n n ℂ) (β : ℝ)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∃ (c : ℕ) (H_C : Matrix (Fin (c + 1)) (Fin (c + 1)) ℂ)
    (σ_C : Matrix (Fin (c + 1)) (Fin (c + 1)) ℂ)
    (Ψ : Matrix (n × Fin (c + 1)) (n × Fin (c + 1)) ℂ →ₗ[ℂ]
      Matrix (n × Fin (c + 1)) (n × Fin (c + 1)) ℂ),
    H_C.IsHermitian ∧ IsDensityMatrix σ_C ∧
    IsThermalOperation (totalHamiltonian H_S H_C) β Ψ ∧
    ∀ ρ, IsDensityMatrix ρ →
      partialTraceRight (Ψ (ρ ⊗ₖ σ_C)) = Φ ρ ∧ partialTraceLeft (Ψ (ρ ⊗ₖ σ_C)) = σ_C

/-- A channel $\Phi$ on $S$ is implemented to diamond-norm accuracy $\varepsilon$ by a thermal
operation aided by an auxiliary resource $(H_A, \omega_A)$ on $A$ if there exists a thermal
operation $\Psi$ on $S \otimes A$ whose reduced channel $\rho \mapsto \operatorname{Tr}_A
[\Psi(\rho \otimes \omega_A)]$ satisfies
$\|((\mathrm{reduceWithAncilla}\;\Psi\;\omega_A - \Phi) \otimes \mathrm{id}_S)(\rho)\|_1 \le
\varepsilon$ for every bipartite density matrix $\rho$ on $S \otimes S$. -/
def IsApproxThermalImplementableWith [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (H_S : Matrix n n ℂ) (β : ℝ) (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (H_A : Matrix m m ℂ) (ω_A : Matrix m m ℂ) (ε : ℝ) : Prop :=
  H_A.IsHermitian ∧ IsDensityMatrix ω_A ∧
  ∃ Ψ : Matrix (n × m) (n × m) ℂ →ₗ[ℂ] Matrix (n × m) (n × m) ℂ,
    IsThermalOperation (totalHamiltonian H_S H_A) β Ψ ∧
    ∀ ρ : Matrix (n × n) (n × n) ℂ, IsDensityMatrix ρ →
      traceNorm (tensorId (reduceWithAncilla Ψ ω_A - Φ) ρ) ≤ ε

/-- The minimal auxiliary Hilbert-space dimension $m + 1$ (recorded via `m : ℕ`) of an auxiliary
resource $(H_A, \omega_A)$ enabling an $\varepsilon$-approximate one-shot implementation of $\Phi$
via thermal operations. -/
def minAuxDimension {d : ℕ} (H_S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (β : ℝ)
    (Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (ε : ℝ) : ℕ :=
  sInf { m : ℕ | ∃ (H_A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (ω_A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
    IsApproxThermalImplementableWith H_S β Φ H_A ω_A ε }

end BasicDefinitions

section APILemmas

variable {n m : Type*}

/-- $\operatorname{Tr}_B(X \otimes Y) = (\operatorname{Tr} Y) X$. -/
@[category test, AMS 15 81]
theorem partialTraceRight_kronecker [Fintype m] (X : Matrix n n ℂ) (Y : Matrix m m ℂ) :
    partialTraceRight (X ⊗ₖ Y) = Y.trace • X := by
  ext i j
  simp [partialTraceRight, Matrix.trace, Finset.mul_sum, mul_comm]

/-- $\operatorname{Tr}_S(X \otimes Y) = (\operatorname{Tr} X) Y$. -/
@[category test, AMS 15 81]
theorem partialTraceLeft_kronecker [Fintype n] (X : Matrix n n ℂ) (Y : Matrix m m ℂ) :
    partialTraceLeft (X ⊗ₖ Y) = X.trace • Y := by
  ext a b
  simp [partialTraceLeft, Matrix.trace, Finset.sum_mul]

/-- The partial trace preserves the total trace: $\operatorname{Tr}(\operatorname{Tr}_B X) =
\operatorname{Tr}(X)$. -/
@[category API, AMS 15 81]
theorem trace_partialTraceRight [Fintype n] [Fintype m] (X : Matrix (n × m) (n × m) ℂ) :
    (partialTraceRight X).trace = X.trace := by
  simp [partialTraceRight, Matrix.trace, Fintype.sum_prod_type]

/-- $(\Phi \otimes \mathrm{id})(X \otimes Y) = \Phi(X) \otimes Y$. -/
@[category test, AMS 15 81]
theorem tensorId_kronecker (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix n n ℂ) (Y : Matrix m m ℂ) :
    tensorId Φ (X ⊗ₖ Y) = Φ X ⊗ₖ Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [tensorId, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.kronecker_apply]
  have h : (Matrix.of fun r s => X r s * Y a b) = Y a b • X := by
    ext r s
    simp [mul_comm]
  rw [h, map_smul]
  simp [mul_comm]

/-- A real diagonal matrix is Hermitian. -/
@[category API, AMS 15]
theorem isHermitian_diagonal_real [DecidableEq n] (d : n → ℝ) :
    (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

/-- The partial trace over $B$ is invariant under local unitary conjugation on $B$ and equivariant
under conjugation on $S$. -/
@[category API, AMS 15 81]
theorem partialTraceRight_conj_kronecker [Fintype n] [Fintype m] [DecidableEq m]
    (X : Matrix (n × m) (n × m) ℂ) (V_S : Matrix n n ℂ) {V_B : Matrix m m ℂ}
    (hVB : V_B ∈ Matrix.unitaryGroup m ℂ) :
    partialTraceRight ((V_S ⊗ₖ V_B) * X * star (V_S ⊗ₖ V_B)) =
      V_S * partialTraceRight X * star V_S := by
  have hstar : star (V_S ⊗ₖ V_B) = star V_S ⊗ₖ star V_B := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.conjTranspose_kronecker V_S V_B
  have hunit : star V_B * V_B = 1 := Matrix.mem_unitaryGroup_iff'.mp hVB
  rw [hstar]
  ext i j
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.kronecker_apply, Fintype.sum_prod_type]
  calc ∑ b : m, ∑ s : n, ∑ c : m, (∑ r : n, ∑ a : m,
          V_S i r * V_B b a * X (r, a) (s, c)) * (star V_S s j * star V_B c b)
      = ∑ s : n, ∑ r : n, ∑ a : m, ∑ c : m,
          (∑ b : m, star V_B c b * V_B b a) * (V_S i r * X (r, a) (s, c) * star V_S s j) := by
          trans ∑ b : m, ∑ s : n, ∑ r : n, ∑ a : m, ∑ c : m,
              star V_B c b * V_B b a * (V_S i r * X (r, a) (s, c) * star V_S s j)
          · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => ?_
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
    _ = ∑ s : n, (∑ r : n, V_S i r * ∑ a : m, X (r, a) (s, a)) * star V_S s j := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hdelta (c : m) : ∑ b : m, star V_B c b * V_B b a = if c = a then 1 else 0 := by
            have := congrFun (congrFun hunit c) a
            simpa [Matrix.mul_apply, Matrix.one_apply] using this
          simp_rw [hdelta]
          simp

/-- The real continuous functional calculus commutes with unitary conjugation. -/
@[category API, AMS 15 47]
theorem cfc_unitary_conj [Fintype n] [DecidableEq n] (f : ℝ → ℝ)
    {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    U * cfc f A * star U = cfc f (U * A * star U) := by
  let u : Matrix.unitaryGroup n ℂ := ⟨U, hU⟩
  let e : Matrix n n ℂ →⋆ₐ[ℝ] Matrix n n ℂ :=
    (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u).toStarAlgHom.restrictScalars ℝ
  have hcont : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hf : ContinuousOn f (spectrum ℝ A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_of_discreteTopology
  have heA : IsSelfAdjoint (e A) := hA.isSelfAdjoint.map e
  have hmap := e.map_cfc f A (hf := hf) (hφ := hcont) (ha := hA.isSelfAdjoint) (hφa := heA)
  simpa [e, u, Unitary.conjStarAlgAut_apply] using hmap

/-- Real continuous functional calculus on a real diagonal matrix acts entrywise. -/
@[category API, AMS 15 47]
theorem cfc_diagonal_real [Fintype n] [DecidableEq n] (f : ℝ → ℝ) (d : n → ℝ) :
    cfc f (Matrix.diagonal (fun i => (d i : ℂ))) =
      Matrix.diagonal (fun i => (f (d i) : ℂ)) := by
  let A : Matrix n n ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  have hA : A.IsHermitian := isHermitian_diagonal_real d
  have hmem (i : n) : d i ∈ spectrum ℝ A := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    have hchar : (Matrix.diagonal (fun j => (d j : ℂ))).charpoly =
        ∏ j, (Polynomial.X - Polynomial.C (d j : ℂ)) := Matrix.charpoly_diagonal _
    have hroot : (A.charpoly).IsRoot (d i : ℂ) := by
      simp [A, hchar, Polynomial.IsRoot, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ i)]
    have hchar2 : A.charpoly = ∏ j, (Polynomial.X - Polynomial.C (hA.eigenvalues j : ℂ)) := by
      simpa [cfc_id' ℝ A] using hA.charpoly_cfc_eq id
    rw [hchar2, Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
    obtain ⟨j, -, hj⟩ := hroot
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    exact ⟨j, Complex.ofReal_injective hj.symm⟩
  let ψ : C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] Matrix n n ℂ :=
    { toFun := fun g => Matrix.diagonal (fun i => (g ⟨d i, hmem i⟩ : ℂ))
      map_one' := by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
      map_mul' := fun g₁ g₂ => by ext i j; by_cases h : i = j <;> simp [h]
      map_zero' := by ext i j; simp
      map_add' := fun g₁ g₂ => by ext i j; by_cases h : i = j <;> simp [h]
      commutes' := fun r => by
        ext i j
        by_cases h : i = j
        · subst h
          simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul]
        · simp [Algebra.algebraMap_eq_smul_one, h]
      map_star' := fun g => by
        ext i j
        by_cases h : i = j
        · subst h; simp [Matrix.star_apply]
        · simp [Matrix.star_apply, h, Ne.symm h] }
  have hψ_cont : Continuous ψ := by
    change Continuous (fun g : C(spectrum ℝ A, ℝ) =>
      fun i j => Matrix.diagonal (fun k => (g ⟨d k, hmem k⟩ : ℂ)) i j)
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    by_cases h : i = j
    · subst h
      have : (fun g : C(spectrum ℝ A, ℝ) =>
          Matrix.diagonal (fun k => (g ⟨d k, hmem k⟩ : ℂ)) i i) =
          fun g => ((g ⟨d i, hmem i⟩ : ℝ) : ℂ) := by
        ext g; simp
      rw [this]
      exact Complex.continuous_ofReal.comp (continuous_eval_const _)
    · have : (fun g : C(spectrum ℝ A, ℝ) =>
          Matrix.diagonal (fun k => (g ⟨d k, hmem k⟩ : ℂ)) i j) = fun _ => 0 := by
        ext g; simp [h]
      rw [this]
      exact continuous_const
  have hψ_id : ψ (.restrict (spectrum ℝ A) (.id ℝ)) = A := by
    ext i j; by_cases h : i = j <;> simp [ψ, A, h]
  have hhom : cfcHom hA.isSelfAdjoint = ψ :=
    cfcHom_eq_of_continuous_of_map_id hA.isSelfAdjoint ψ hψ_cont hψ_id
  have hf : ContinuousOn f (spectrum ℝ A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_of_discreteTopology
  rw [cfc_apply f A hA.isSelfAdjoint hf, hhom]
  rfl

/-- The unnormalized Gibbs operator $e^{-\beta H}$ of a Hermitian Hamiltonian is positive
definite. -/
@[category API, AMS 15 47 81]
theorem gibbsUnnormalized_posDef [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbsUnnormalized H β).PosDef := by
  have hβH : ((-β) • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hH.eq]
  rw [gibbsUnnormalized, hβH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ Real.exp ∘ hβH.eigenvalues)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i => Complex.zero_lt_real.mpr (Real.exp_pos _)
  have hU := hβH.eigenvectorUnitary.2
  have hinj : Function.Injective (fun v => v ᵥ* (hβH.eigenvectorUnitary : Matrix n n ℂ)) := by
    intro v w h
    have h' := congrArg (· ᵥ* star (hβH.eigenvectorUnitary : Matrix n n ℂ)) h
    simpa [Matrix.vecMul_vecMul, Matrix.mem_unitaryGroup_iff.mp hU] using h'
  simpa [Matrix.star_eq_conjTranspose] using
    hdiag.mul_mul_conjTranspose_same (B := (hβH.eigenvectorUnitary : Matrix n n ℂ)) hinj

/-- The partition function $\operatorname{Tr}(e^{-\beta H})$ of a nonempty system with Hermitian
Hamiltonian is nonzero. -/
@[category API, AMS 15 81]
theorem trace_gibbsUnnormalized_ne_zero [Fintype n] [Nonempty n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbsUnnormalized H β).trace ≠ 0 :=
  ne_of_gt (gibbsUnnormalized_posDef hH β).trace_pos

/-- The Gibbs state $\gamma(H, \beta)$ is positive definite on any nonempty system. -/
@[category API, AMS 15 47 81]
theorem gibbsState_posDef [Fintype n] [Nonempty n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbsState H β).PosDef := by
  have hpd := gibbsUnnormalized_posDef hH β
  exact hpd.smul (inv_pos.mpr hpd.trace_pos)

/-- The Gibbs state $\gamma(H, \beta)$ of a nonempty system with Hermitian Hamiltonian is a
density matrix. -/
@[category API, AMS 15 47 81]
theorem isDensityMatrix_gibbsState [Fintype n] [Nonempty n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    IsDensityMatrix (gibbsState H β) := by
  refine ⟨(gibbsState_posDef hH β).posSemidef, ?_⟩
  rw [gibbsState, Matrix.trace_smul, smul_eq_mul]
  exact inv_mul_cancel₀ (trace_gibbsUnnormalized_ne_zero hH β)

/-- For the trivial Hamiltonian $H = 0$, the Gibbs state is the maximally mixed state
$I / \dim S$. -/
@[category test, AMS 15 81]
theorem gibbsState_zero [Fintype n] [DecidableEq n] (β : ℝ) :
    gibbsState (0 : Matrix n n ℂ) β =
      ((Fintype.card n : ℂ)⁻¹ : ℂ) • (1 : Matrix n n ℂ) := by
  have h0 : gibbsUnnormalized (0 : Matrix n n ℂ) β = 1 := by
    rw [gibbsUnnormalized, smul_zero]
    have hdiag : (0 : Matrix n n ℂ) = Matrix.diagonal (fun _ : n => ((0 : ℝ) : ℂ)) := by
      ext i j; simp
    rw [hdiag, cfc_diagonal_real]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  simp [gibbsState, h0, Matrix.trace_one]

/-- For a trivial Hamiltonian $H = 0$ on a nonempty system, Gibbs-preserving maps coincide with
unital quantum channels. -/
@[category test, AMS 15 81]
theorem isGibbsPreserving_zero_iff_unital [Fintype n] [Nonempty n] [DecidableEq n]
    (β : ℝ) (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsGibbsPreserving (0 : Matrix n n ℂ) β Φ ↔ IsQuantumChannel Φ ∧ Φ 1 = 1 := by
  rw [IsGibbsPreserving, gibbsState_zero, map_smul]
  have hc : ((Fintype.card n : ℂ)⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  constructor
  · rintro ⟨hch, hfix⟩
    exact ⟨hch, smul_right_injective _ hc hfix⟩
  · rintro ⟨hch, h1⟩
    exact ⟨hch, by rw [h1]⟩

/-- The spectral decomposition of a Hermitian matrix written in diagonal form. -/
@[category API, AMS 15]
theorem isHermitian_spectral_eq [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
      star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

/-- The Kronecker product of two unitary matrices is unitary. -/
@[category API, AMS 15 81]
theorem kronecker_mem_unitaryGroup [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {U : Matrix n n ℂ} {V : Matrix m m ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hV : V ∈ Matrix.unitaryGroup m ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (n × m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (U ⊗ₖ V) = star U ⊗ₖ star V := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.conjTranspose_kronecker U V
  rw [hstar, ← Matrix.mul_kronecker_mul, Matrix.mem_unitaryGroup_iff.mp hU,
    Matrix.mem_unitaryGroup_iff.mp hV, Matrix.one_kronecker_one]

/-- The non-interacting joint Hamiltonian $H_S \otimes I_B + I_S \otimes H_B$ of two Hermitian
Hamiltonians is Hermitian. -/
@[category API, AMS 15 81]
theorem totalHamiltonian_isHermitian [DecidableEq n] [DecidableEq m]
    {H_S : Matrix n n ℂ} {H_B : Matrix m m ℂ} (hS : H_S.IsHermitian) (hB : H_B.IsHermitian) :
    (totalHamiltonian H_S H_B).IsHermitian := by
  rw [Matrix.IsHermitian, totalHamiltonian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_one, hS.eq, hB.eq]

/-- Diagonalization of $H_S \otimes I_B + I_S \otimes H_B$ in the product eigenbasis. -/
@[category API, AMS 15 81]
theorem totalHamiltonian_spectral [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {H_S : Matrix n n ℂ} {H_B : Matrix m m ℂ} (hS : H_S.IsHermitian) (hB : H_B.IsHermitian) :
    totalHamiltonian H_S H_B =
      ((hS.eigenvectorUnitary : Matrix n n ℂ) ⊗ₖ (hB.eigenvectorUnitary : Matrix m m ℂ)) *
        Matrix.diagonal (fun p : n × m => ((hS.eigenvalues p.1 + hB.eigenvalues p.2 : ℝ) : ℂ)) *
        star ((hS.eigenvectorUnitary : Matrix n n ℂ) ⊗ₖ
          (hB.eigenvectorUnitary : Matrix m m ℂ)) := by
  let US : Matrix n n ℂ := (hS.eigenvectorUnitary : Matrix n n ℂ)
  let UB : Matrix m m ℂ := (hB.eigenvectorUnitary : Matrix m m ℂ)
  have hUS : US ∈ Matrix.unitaryGroup n ℂ := hS.eigenvectorUnitary.2
  have hUB : UB ∈ Matrix.unitaryGroup m ℂ := hB.eigenvectorUnitary.2
  have hstar : star (US ⊗ₖ UB) = star US ⊗ₖ star UB := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.conjTranspose_kronecker US UB
  have h1S : (1 : Matrix n n ℂ) = US * 1 * star US := by
    simp [Matrix.mem_unitaryGroup_iff.mp hUS]
  have h1B : (1 : Matrix m m ℂ) = UB * 1 * star UB := by
    simp [Matrix.mem_unitaryGroup_iff.mp hUB]
  have hdiag :
      Matrix.diagonal (fun i => (hS.eigenvalues i : ℂ)) ⊗ₖ (1 : Matrix m m ℂ) +
        (1 : Matrix n n ℂ) ⊗ₖ Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ)) =
      Matrix.diagonal (fun p : n × m => ((hS.eigenvalues p.1 + hB.eigenvalues p.2 : ℝ) : ℂ)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases h1 : i = j <;> by_cases h2 : a = b <;> simp [h1, h2]
  rw [totalHamiltonian, hstar, ← hdiag]
  calc H_S ⊗ₖ (1 : Matrix m m ℂ) + (1 : Matrix n n ℂ) ⊗ₖ H_B
      = (US * Matrix.diagonal (fun i => (hS.eigenvalues i : ℂ)) * star US) ⊗ₖ (UB * 1 * star UB) +
        (US * 1 * star US) ⊗ₖ
          (UB * Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ)) * star UB) := by
          rw [← isHermitian_spectral_eq hS, ← isHermitian_spectral_eq hB, ← h1S, ← h1B]
    _ = (US ⊗ₖ UB) * (Matrix.diagonal (fun i => (hS.eigenvalues i : ℂ)) ⊗ₖ 1) *
          (star US ⊗ₖ star UB) +
        (US ⊗ₖ UB) * (1 ⊗ₖ Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ))) *
          (star US ⊗ₖ star UB) := by
          simp only [Matrix.mul_kronecker_mul]
    _ = (US ⊗ₖ UB) * (Matrix.diagonal (fun i => (hS.eigenvalues i : ℂ)) ⊗ₖ 1 +
          1 ⊗ₖ Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ))) * (star US ⊗ₖ star UB) := by
          rw [← Matrix.add_mul, ← Matrix.mul_add]

/-- The unnormalized Gibbs operator of a non-interacting joint Hamiltonian factors as a tensor
product: $e^{-\beta (H_S \otimes I_B + I_S \otimes H_B)} = e^{-\beta H_S} \otimes e^{-\beta H_B}$.
-/
@[category API, AMS 15 47 81]
theorem gibbsUnnormalized_totalHamiltonian [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {H_S : Matrix n n ℂ} {H_B : Matrix m m ℂ} (hS : H_S.IsHermitian) (hB : H_B.IsHermitian)
    (β : ℝ) :
    gibbsUnnormalized (totalHamiltonian H_S H_B) β =
      gibbsUnnormalized H_S β ⊗ₖ gibbsUnnormalized H_B β := by
  let US : Matrix n n ℂ := (hS.eigenvectorUnitary : Matrix n n ℂ)
  let UB : Matrix m m ℂ := (hB.eigenvectorUnitary : Matrix m m ℂ)
  have hUS : US ∈ Matrix.unitaryGroup n ℂ := hS.eigenvectorUnitary.2
  have hUB : UB ∈ Matrix.unitaryGroup m ℂ := hB.eigenvectorUnitary.2
  have hU : US ⊗ₖ UB ∈ Matrix.unitaryGroup (n × m) ℂ := kronecker_mem_unitaryGroup hUS hUB
  have hstar : star (US ⊗ₖ UB) = star US ⊗ₖ star UB := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.conjTranspose_kronecker US UB
  have htot : (-β) • totalHamiltonian H_S H_B =
      (US ⊗ₖ UB) * Matrix.diagonal (fun p : n × m =>
        (((-β) * (hS.eigenvalues p.1 + hB.eigenvalues p.2) : ℝ) : ℂ)) * star (US ⊗ₖ UB) := by
    rw [totalHamiltonian_spectral hS hB, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext p q
    by_cases h : p = q
    · subst h; simp [Complex.real_smul]; ring
    · simp [h]
  rw [gibbsUnnormalized, htot, ← cfc_unitary_conj Real.exp (isHermitian_diagonal_real _) hU,
    cfc_diagonal_real]
  have hdiag_mul :
      Matrix.diagonal (fun p : n × m =>
        (Real.exp ((-β) * (hS.eigenvalues p.1 + hB.eigenvalues p.2)) : ℂ)) =
      Matrix.diagonal (fun i => (Real.exp ((-β) * hS.eigenvalues i) : ℂ)) ⊗ₖ
        Matrix.diagonal (fun j => (Real.exp ((-β) * hB.eigenvalues j) : ℂ)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases h1 : i = j <;> by_cases h2 : a = b <;>
      simp [h1, h2, mul_add, Real.exp_add]
  rw [hdiag_mul, hstar, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  congr 1
  · have hS' : (-β) • H_S =
        US * Matrix.diagonal (fun i => (((-β) * hS.eigenvalues i : ℝ) : ℂ)) * star US := by
      conv_lhs => rw [isHermitian_spectral_eq hS]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul]
    rw [gibbsUnnormalized, hS', ← cfc_unitary_conj Real.exp (isHermitian_diagonal_real _) hUS,
      cfc_diagonal_real]
  · have hB' : (-β) • H_B =
        UB * Matrix.diagonal (fun j => (((-β) * hB.eigenvalues j : ℝ) : ℂ)) * star UB := by
      conv_lhs => rw [isHermitian_spectral_eq hB]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul]
    rw [gibbsUnnormalized, hB', ← cfc_unitary_conj Real.exp (isHermitian_diagonal_real _) hUB,
      cfc_diagonal_real]

/-- The Gibbs state of a non-interacting joint Hamiltonian is the product of the local Gibbs
states: $\gamma(H_S \otimes I_B + I_S \otimes H_B, \beta) = \gamma_S \otimes \gamma_B$. -/
@[category API, AMS 15 47 81]
theorem gibbsState_totalHamiltonian [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {H_S : Matrix n n ℂ} {H_B : Matrix m m ℂ} (hS : H_S.IsHermitian) (hB : H_B.IsHermitian)
    (β : ℝ) :
    gibbsState (totalHamiltonian H_S H_B) β = gibbsState H_S β ⊗ₖ gibbsState H_B β := by
  simp only [gibbsState, gibbsUnnormalized_totalHamiltonian hS hB β, Matrix.trace_kronecker,
    mul_inv, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, mul_comm]

/-- Any unitary commuting with $H_S \otimes I_B + I_S \otimes H_B$ preserves the joint Gibbs
state $\gamma_S \otimes \gamma_B$. -/
@[category API, AMS 15 47 81]
theorem unitary_conj_gibbsState_totalHamiltonian
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {H_S : Matrix n n ℂ} {H_B : Matrix m m ℂ} (hS : H_S.IsHermitian) (hB : H_B.IsHermitian)
    (β : ℝ) {U : Matrix (n × m) (n × m) ℂ} (hU : U ∈ Matrix.unitaryGroup (n × m) ℂ)
    (hcomm : Commute U (totalHamiltonian H_S H_B)) :
    U * (gibbsState H_S β ⊗ₖ gibbsState H_B β) * star U =
      gibbsState H_S β ⊗ₖ gibbsState H_B β := by
  rw [← gibbsState_totalHamiltonian hS hB β, gibbsState, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hcomm_exp : Commute (gibbsUnnormalized (totalHamiltonian H_S H_B) β) U :=
    (hcomm.symm.smul_left (-β)).cfc_real Real.exp
  rw [← hcomm_exp.eq, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mul_one]

open scoped MatrixOrder in
/-- Every thermal operation is a quantum channel (completely positive and trace-preserving). -/
@[category API, AMS 15 47 81]
theorem IsThermalOperation.isQuantumChannel [Fintype n] [DecidableEq n]
    {H_S : Matrix n n ℂ} {β : ℝ} {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsThermalOperation H_S β Φ) : IsQuantumChannel Φ := by
  obtain ⟨k, H_B, hHB, U, hU, -, hform⟩ := hΦ
  have hγ : IsDensityMatrix (gibbsState H_B β) := isDensityMatrix_gibbsState hHB β
  constructor
  · obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hγ.1.nonneg
    have hγ_entry (a c : Fin (k + 1)) :
        gibbsState H_B β a c = ∑ r : Fin (k + 1), star (S r a) * S r c := by
      simpa [Matrix.mul_apply, Matrix.star_apply] using congrFun (congrFun hS a) c
    let v (b r : Fin (k + 1)) : n × n → ℂ :=
      fun p => ∑ a : Fin (k + 1), U (p.2, b) (p.1, a) * star (S r a)
    have hchoi : choiMatrix Φ =
        ∑ b : Fin (k + 1), ∑ r : Fin (k + 1), Matrix.vecMulVec (v b r) (star (v b r)) := by
      ext ⟨i, u⟩ ⟨j, w⟩
      simp only [choiMatrix, hform, partialTraceRight, Matrix.sum_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.single_apply,
        Matrix.star_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hlhs :
          (∑ x : n, ∑ c : Fin (k + 1),
            (∑ y : n, ∑ a : Fin (k + 1),
              U (u, b) (y, a) * ((if i = y ∧ j = x then (1 : ℂ) else 0) * gibbsState H_B β a c)) *
            star (U (w, b) (x, c))) =
          ∑ a : Fin (k + 1), ∑ c : Fin (k + 1),
            U (u, b) (i, a) * gibbsState H_B β a c * star (U (w, b) (j, c)) := by
        trans ∑ x : n, ∑ c : Fin (k + 1),
            (∑ a : Fin (k + 1), U (u, b) (i, a) *
              ((if j = x then (1 : ℂ) else 0) * gibbsState H_B β a c)) *
            star (U (w, b) (x, c))
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          have h1 (y : n) :
              U (u, b) (y, a) * ((if i = y ∧ j = x then (1 : ℂ) else 0) * gibbsState H_B β a c) =
              if i = y then
                U (u, b) (y, a) * ((if j = x then (1 : ℂ) else 0) * gibbsState H_B β a c)
              else 0 := by
            by_cases hi : i = y <;> simp [hi]
          simp_rw [h1]
          simp
        · rw [Finset.sum_comm]
          trans ∑ c : Fin (k + 1),
              (∑ a : Fin (k + 1), U (u, b) (i, a) * gibbsState H_B β a c) *
              star (U (w, b) (j, c))
          · refine Finset.sum_congr rfl fun c _ => ?_
            have h2 (x : n) :
                (∑ a : Fin (k + 1), U (u, b) (i, a) *
                  ((if j = x then (1 : ℂ) else 0) * gibbsState H_B β a c)) *
                  star (U (w, b) (x, c)) =
                if j = x then
                  (∑ a : Fin (k + 1), U (u, b) (i, a) * gibbsState H_B β a c) *
                    star (U (w, b) (x, c))
                else 0 := by
              by_cases hj : j = x <;> simp [hj]
            simp_rw [h2]
            simp
          · simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
      rw [hlhs]
      simp_rw [hγ_entry]
      simp only [v, Finset.sum_mul, Finset.mul_sum]
      trans ∑ a : Fin (k + 1), ∑ c : Fin (k + 1), ∑ r : Fin (k + 1),
          U (u, b) (i, a) * star (S r a) * (star (U (w, b) (j, c)) * S r c)
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun r _ => by ring
      · trans ∑ r : Fin (k + 1), ∑ a : Fin (k + 1), ∑ c : Fin (k + 1),
            U (u, b) (i, a) * star (S r a) * (star (U (w, b) (j, c)) * S r c)
        · trans ∑ a : Fin (k + 1), ∑ r : Fin (k + 1), ∑ c : Fin (k + 1),
              U (u, b) (i, a) * star (S r a) * (star (U (w, b) (j, c)) * S r c)
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
          simp only [star_sum, star_mul, star_star, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
    rw [IsCompletelyPositive, hchoi]
    exact Matrix.posSemidef_sum _ fun b _ =>
      Matrix.posSemidef_sum _ fun r _ => Matrix.posSemidef_vecMulVec_self_star _
  · intro X
    rw [hform, trace_partialTraceRight, Matrix.trace_mul_cycle,
      Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul, Matrix.trace_kronecker, hγ.2, mul_one]

/-- Every thermal operation is Gibbs-preserving. -/
@[category API, AMS 15 47 81]
theorem IsThermalOperation.isGibbsPreserving [Fintype n] [DecidableEq n]
    {H_S : Matrix n n ℂ} (hS : H_S.IsHermitian) {β : ℝ}
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsThermalOperation H_S β Φ) :
    IsGibbsPreserving H_S β Φ := by
  refine ⟨hΦ.isQuantumChannel, ?_⟩
  obtain ⟨k, H_B, hHB, U, hU, hcomm, hform⟩ := hΦ
  rw [hform, unitary_conj_gibbsState_totalHamiltonian hS hHB β hU hcomm,
    partialTraceRight_kronecker, (isDensityMatrix_gibbsState hHB β).2, one_smul]

/-- Time evolution of a real diagonal matrix acts entrywise by $e^{-it d_j}$. -/
@[category API, AMS 15 47 81]
theorem timeEvolution_diagonal [Fintype n] [DecidableEq n] (d : n → ℝ) (t : ℝ) :
    timeEvolution (Matrix.diagonal (fun i => (d i : ℂ))) t =
      Matrix.diagonal (fun i => Complex.exp (-(t : ℂ) * Complex.I * (d i : ℂ))) := by
  rw [timeEvolution, cfc_diagonal_real, cfc_diagonal_real]
  ext i j
  by_cases h : i = j
  · subst h
    have hexp : Complex.exp (-(t : ℂ) * Complex.I * (d i : ℂ)) =
        (Real.cos (t * d i) : ℂ) - Complex.I * (Real.sin (t * d i) : ℂ) := by
      have harg : -(t : ℂ) * Complex.I * (d i : ℂ) = ((-(t * d i) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, hexp]
  · simp [h]

/-- Time evolution commutes with unitary conjugation of a Hermitian Hamiltonian. -/
@[category API, AMS 15 47 81]
theorem timeEvolution_unitary_conj [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (t : ℝ) :
    U * timeEvolution H t * star U = timeEvolution (U * H * star U) t := by
  simp only [timeEvolution, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    cfc_unitary_conj _ hH hU]

/-- The time evolution operator $e^{-it H}$ of a Hermitian Hamiltonian is unitary. -/
@[category API, AMS 15 47 81]
theorem timeEvolution_mem_unitaryGroup [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    timeEvolution H t ∈ Matrix.unitaryGroup n ℂ := by
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hU : U ∈ Matrix.unitaryGroup n ℂ := hH.eigenvectorUnitary.2
  rw [isHermitian_spectral_eq hH,
    ← timeEvolution_unitary_conj (isHermitian_diagonal_real _) hU t,
    timeEvolution_diagonal, Matrix.mem_unitaryGroup_iff]
  have hdiag :
      Matrix.diagonal (fun i => Complex.exp (-(t : ℂ) * Complex.I * (hH.eigenvalues i : ℂ))) *
        star (Matrix.diagonal
          (fun i => Complex.exp (-(t : ℂ) * Complex.I * (hH.eigenvalues i : ℂ)))) = 1 := by
    ext i j
    by_cases h : i = j
    · subst h
      have hstar_diag :
          star (Matrix.diagonal (fun k =>
            Complex.exp (-(t : ℂ) * Complex.I * (hH.eigenvalues k : ℂ)))) i i =
          Complex.exp ((t : ℂ) * Complex.I * (hH.eigenvalues i : ℂ)) := by
        rw [Matrix.star_apply, Matrix.diagonal_apply_eq, Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp
      rw [Matrix.diagonal_mul, hstar_diag, Matrix.one_apply_eq, ← Complex.exp_add]
      have hzero : -(t : ℂ) * Complex.I * (hH.eigenvalues i : ℂ) +
          (t : ℂ) * Complex.I * (hH.eigenvalues i : ℂ) = 0 := by ring
      rw [hzero, Complex.exp_zero]
    · simp [Matrix.diagonal_mul, Matrix.star_apply, h, Ne.symm h]
  let D : Matrix n n ℂ :=
    Matrix.diagonal (fun i => Complex.exp (-(t : ℂ) * Complex.I * (hH.eigenvalues i : ℂ)))
  calc (U * D * star U) * star (U * D * star U)
      = (U * D * star U) * (U * star D * star U) := by
          simp [star_mul, Matrix.mul_assoc]
    _ = U * D * (star U * U) * star D * star U := by
          simp [Matrix.mul_assoc]
    _ = U * (D * star D) * star U := by
          rw [Matrix.mem_unitaryGroup_iff'.mp hU]; simp [Matrix.mul_assoc]
    _ = U * star U := by rw [hdiag, Matrix.mul_one]
    _ = 1 := Matrix.mem_unitaryGroup_iff.mp hU

/-- Time evolution of a non-interacting joint Hamiltonian factors as a tensor product:
$e^{-it(H_S \otimes I_B + I_S \otimes H_B)} = e^{-it H_S} \otimes e^{-it H_B}$. -/
@[category API, AMS 15 47 81]
theorem timeEvolution_totalHamiltonian [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {H_S : Matrix n n ℂ} {H_B : Matrix m m ℂ} (hS : H_S.IsHermitian) (hB : H_B.IsHermitian)
    (t : ℝ) :
    timeEvolution (totalHamiltonian H_S H_B) t = timeEvolution H_S t ⊗ₖ timeEvolution H_B t := by
  let US : Matrix n n ℂ := (hS.eigenvectorUnitary : Matrix n n ℂ)
  let UB : Matrix m m ℂ := (hB.eigenvectorUnitary : Matrix m m ℂ)
  have hUS : US ∈ Matrix.unitaryGroup n ℂ := hS.eigenvectorUnitary.2
  have hUB : UB ∈ Matrix.unitaryGroup m ℂ := hB.eigenvectorUnitary.2
  have hU : US ⊗ₖ UB ∈ Matrix.unitaryGroup (n × m) ℂ := kronecker_mem_unitaryGroup hUS hUB
  have hstar : star (US ⊗ₖ UB) = star US ⊗ₖ star UB := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.conjTranspose_kronecker US UB
  rw [totalHamiltonian_spectral hS hB,
    ← timeEvolution_unitary_conj (isHermitian_diagonal_real _) hU t,
    timeEvolution_diagonal]
  have hdiag_mul :
      Matrix.diagonal (fun p : n × m =>
        Complex.exp (-(t : ℂ) * Complex.I * ((hS.eigenvalues p.1 + hB.eigenvalues p.2 : ℝ) : ℂ))) =
      Matrix.diagonal (fun i => Complex.exp (-(t : ℂ) * Complex.I * (hS.eigenvalues i : ℂ))) ⊗ₖ
        Matrix.diagonal (fun j => Complex.exp (-(t : ℂ) * Complex.I * (hB.eigenvalues j : ℂ))) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases h1 : i = j <;> by_cases h2 : a = b
    · subst h1; subst h2
      simp only [Matrix.diagonal_apply_eq, Matrix.kronecker_apply, ← Complex.exp_add]
      congr 1; push_cast; ring
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [hdiag_mul, hstar, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  congr 1
  · rw [← timeEvolution_diagonal, timeEvolution_unitary_conj (isHermitian_diagonal_real _) hUS t,
      ← isHermitian_spectral_eq hS]
  · rw [← timeEvolution_diagonal, timeEvolution_unitary_conj (isHermitian_diagonal_real _) hUB t,
      ← isHermitian_spectral_eq hB]

/-- Every thermal operation is time-covariant: it commutes with $\rho \mapsto e^{-it H_S} \rho
e^{it H_S}$ for all $t \in \mathbb{R}$. -/
@[category API, AMS 15 47 81]
theorem IsThermalOperation.isTimeCovariant [Fintype n] [DecidableEq n]
    {H_S : Matrix n n ℂ} (hS : H_S.IsHermitian) {β : ℝ}
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsThermalOperation H_S β Φ) :
    IsTimeCovariant H_S Φ := by
  obtain ⟨k, H_B, hHB, U, hU, hcomm, hform⟩ := hΦ
  intro t ρ
  let VS := timeEvolution H_S t
  let VB := timeEvolution H_B t
  let V := timeEvolution (totalHamiltonian H_S H_B) t
  have hVB : VB ∈ Matrix.unitaryGroup (Fin (k + 1)) ℂ := timeEvolution_mem_unitaryGroup hHB t
  have hV_eq : V = VS ⊗ₖ VB := timeEvolution_totalHamiltonian hS hHB t
  have hV_star : star V = star VS ⊗ₖ star VB := by
    rw [hV_eq]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.conjTranspose_kronecker VS VB
  have hcomm_V : Commute U V := by
    have hc : Commute U (cfc (fun x : ℝ => Real.cos (t * x)) (totalHamiltonian H_S H_B)) :=
      (hcomm.symm.cfc_real _).symm
    have hs : Commute U (cfc (fun x : ℝ => Real.sin (t * x)) (totalHamiltonian H_S H_B)) :=
      (hcomm.symm.cfc_real _).symm
    exact hc.sub_right (hs.smul_right Complex.I)
  have hcomm_starV : Commute (star V) (star U) := by
    simpa [Commute, SemiconjBy, star_mul] using congrArg star hcomm_V.eq
  have hVB_gibbs : VB * gibbsState H_B β * star VB = gibbsState H_B β := by
    have hcomm_c : Commute (cfc (fun x : ℝ => Real.cos (t * x)) H_B) (gibbsUnnormalized H_B β) :=
      ((Commute.refl H_B).smul_right (-β)).cfc_real _ |>.symm.cfc_real _ |>.symm
    have hcomm_s : Commute (cfc (fun x : ℝ => Real.sin (t * x)) H_B) (gibbsUnnormalized H_B β) :=
      ((Commute.refl H_B).smul_right (-β)).cfc_real _ |>.symm.cfc_real _ |>.symm
    have hcomm_VB : Commute VB (gibbsUnnormalized H_B β) :=
      hcomm_c.sub_left (hcomm_s.smul_left Complex.I)
    rw [gibbsState, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [hcomm_VB.eq, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hVB, Matrix.mul_one]
  rw [hform, hform, ← partialTraceRight_conj_kronecker _ VS hVB]
  congr 1
  calc U * ((VS * ρ * star VS) ⊗ₖ gibbsState H_B β) * star U
      = U * ((VS * ρ * star VS) ⊗ₖ (VB * gibbsState H_B β * star VB)) * star U := by
          rw [hVB_gibbs]
    _ = U * (V * (ρ ⊗ₖ gibbsState H_B β) * star V) * star U := by
          rw [hV_star, hV_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    _ = (U * V) * (ρ ⊗ₖ gibbsState H_B β) * (star V * star U) := by
          simp [Matrix.mul_assoc]
    _ = (V * U) * (ρ ⊗ₖ gibbsState H_B β) * (star U * star V) := by
          rw [hcomm_V.eq, hcomm_starV.eq]
    _ = (VS ⊗ₖ VB) * (U * (ρ ⊗ₖ gibbsState H_B β) * star U) * star (VS ⊗ₖ VB) := by
          rw [hV_eq]; simp [Matrix.mul_assoc]

/-- The identity channel is a thermal operation for any Hamiltonian and inverse temperature. -/
@[category test, AMS 15 81]
theorem isThermalOperation_id [Fintype n] [DecidableEq n]
    (H_S : Matrix n n ℂ) (β : ℝ) :
    IsThermalOperation H_S β LinearMap.id := by
  refine ⟨0, 0, Matrix.isHermitian_zero, 1, one_mem _, Commute.one_left _, fun ρ => ?_⟩
  simp [gibbsState_zero, partialTraceRight_kronecker]

/-- Every thermal operation is a catalytic thermal operation (using a trivial one-dimensional
catalyst). -/
@[category API, AMS 15 81]
theorem IsThermalOperation.isCatalyticThermalOperation [Fintype n] [DecidableEq n]
    {H_S : Matrix n n ℂ} {β : ℝ} {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsThermalOperation H_S β Φ) :
    IsCatalyticThermalOperation H_S β Φ := by
  have htp : IsTracePreserving Φ := hΦ.isQuantumChannel.2
  obtain ⟨k, H_B, hHB, U, hU, hcomm, hform⟩ := hΦ
  let Ψ : Matrix (n × Fin 1) (n × Fin 1) ℂ →ₗ[ℂ] Matrix (n × Fin 1) (n × Fin 1) ℂ :=
    { toFun := fun X =>
        Matrix.of fun i j => Φ (Matrix.of fun r s => X (r, 0) (s, 0)) i.1 j.1
      map_add' := fun X Y => by
        ext i j
        have h : (Matrix.of fun r s => (X + Y) (r, 0) (s, 0)) =
            (Matrix.of fun r s => X (r, 0) (s, 0)) +
              (Matrix.of fun r s => Y (r, 0) (s, 0)) := by ext r s; rfl
        change Φ (Matrix.of fun r s => (X + Y) (r, 0) (s, 0)) i.1 j.1 =
          Φ (Matrix.of fun r s => X (r, 0) (s, 0)) i.1 j.1 +
            Φ (Matrix.of fun r s => Y (r, 0) (s, 0)) i.1 j.1
        rw [h, map_add]
        rfl
      map_smul' := fun c X => by
        ext i j
        have h : (Matrix.of fun r s => (c • X) (r, 0) (s, 0)) =
            c • (Matrix.of fun r s => X (r, 0) (s, 0)) := by ext r s; rfl
        change Φ (Matrix.of fun r s => (c • X) (r, 0) (s, 0)) i.1 j.1 =
          c * Φ (Matrix.of fun r s => X (r, 0) (s, 0)) i.1 j.1
        rw [h, map_smul]
        rfl }
  let e : (n × Fin 1) × Fin (k + 1) ≃ n × Fin (k + 1) :=
    { toFun := fun p => (p.1.1, p.2)
      invFun := fun p => ((p.1, 0), p.2)
      left_inv := fun ⟨⟨_, a⟩, _⟩ => by cases Fin.eq_zero a; rfl
      right_inv := fun _ => rfl }
  let U' : Matrix ((n × Fin 1) × Fin (k + 1)) ((n × Fin 1) × Fin (k + 1)) ℂ :=
    U.submatrix e e
  have hU' : U' ∈ Matrix.unitaryGroup ((n × Fin 1) × Fin (k + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    have hmul := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) (e p)) (e q)
    simp only [U', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.star_apply, Matrix.one_apply]
    rw [e.sum_comp (fun x => U (e p) x * star (U (e q) x))]
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, e.injective.eq_iff] using hmul
  have hH_sub :
      totalHamiltonian (totalHamiltonian H_S (0 : Matrix (Fin 1) (Fin 1) ℂ)) H_B =
        (totalHamiltonian H_S H_B).submatrix e e := by
    ext ⟨⟨i, a⟩, b⟩ ⟨⟨j, c⟩, d⟩
    cases Fin.eq_zero a; cases Fin.eq_zero c
    simp [totalHamiltonian, e, Matrix.one_apply]
  have hcomm' :
      Commute U' (totalHamiltonian (totalHamiltonian H_S (0 : Matrix (Fin 1) (Fin 1) ℂ)) H_B) := by
    rw [Commute, SemiconjBy, hH_sub]
    ext p q
    have h := congrFun (congrFun hcomm.eq (e p)) (e q)
    simp only [U', Matrix.mul_apply, Matrix.submatrix_apply]
    rw [e.sum_comp (fun x => U (e p) x * totalHamiltonian H_S H_B x (e q)),
      e.sum_comp (fun x => totalHamiltonian H_S H_B (e p) x * U x (e q))]
    simpa [Matrix.mul_apply] using h
  have hΨ_TO : IsThermalOperation (totalHamiltonian H_S (0 : Matrix (Fin 1) (Fin 1) ℂ)) β Ψ := by
    refine ⟨k, H_B, hHB, U', hU', hcomm', fun X => ?_⟩
    ext ⟨i, a⟩ ⟨j, c⟩
    cases Fin.eq_zero a; cases Fin.eq_zero c
    change Φ (Matrix.of fun r s => X (r, 0) (s, 0)) i j =
      partialTraceRight (U' * (X ⊗ₖ gibbsState H_B β) * star U') (i, 0) (j, 0)
    rw [hform]
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.star_apply, U', Matrix.submatrix_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    symm
    refine Fintype.sum_equiv e _ _ fun ⟨⟨x, ax⟩, bx⟩ => ?_
    cases Fin.eq_zero ax
    congr 1
    refine Fintype.sum_equiv e _ _ fun ⟨⟨y, ay⟩, by_⟩ => ?_
    cases Fin.eq_zero ay
    rfl
  refine ⟨0, 0, 1, Ψ, Matrix.isHermitian_zero, ⟨Matrix.PosSemidef.one, by simp⟩, hΨ_TO,
    fun ρ hρ => ?_⟩
  have hΨ_prod :
      Ψ (ρ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) = Φ ρ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext ⟨i, a⟩ ⟨j, c⟩
    cases Fin.eq_zero a; cases Fin.eq_zero c
    have hmat : (Matrix.of fun r s => (ρ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) (r, 0) (s, 0)) = ρ := by
      ext r s; simp
    change Φ (Matrix.of fun r s => (ρ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) (r, 0) (s, 0)) i j =
      (Φ ρ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) (i, 0) (j, 0)
    rw [hmat]
    simp
  rw [hΨ_prod, partialTraceRight_kronecker, partialTraceLeft_kronecker, htp ρ, hρ.2]
  simp

end APILemmas

section ResearchProblems

/--
**Open Quantum Problem 46 (background question, Faist–Oppenheim–Renner [FOR15]).**
Is every Gibbs-preserving quantum channel a thermal operation?

No. While every thermal operation is Gibbs-preserving (`IsThermalOperation.isGibbsPreserving`) and
time-covariant (`IsThermalOperation.isTimeCovariant`), Faist, Oppenheim, and Renner [FOR15]
constructed a single-qubit Gibbs-preserving channel that creates coherence in the energy eigenbasis
and therefore cannot be realized as a thermal operation.
-/
@[category research solved, question, AMS 15 47 81]
theorem gibbs_preserving_vs_thermal_operations :
    ¬ ∀ (d : ℕ) (H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (β : ℝ)
        (Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ]
          Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ),
      H.IsHermitian → 0 ≤ β → IsGibbsPreserving H β Φ → IsThermalOperation H β Φ := by
  sorry

/--
Faist, Oppenheim, and Renner [FOR15]: on a single qubit ($d = 2$) with nondegenerate Hamiltonian
$H = \operatorname{diag}(0, E)$ ($E > 0$) at inverse temperature $\beta > 0$, there exists a
Gibbs-preserving quantum channel that is not a thermal operation.
-/
@[category research solved, AMS 15 47 81]
theorem gibbs_preserving_vs_thermal_operations.variants.qubit (E β : ℝ)
    (hE : 0 < E) (hβ : 0 < β) :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      IsGibbsPreserving (Matrix.diagonal ![(0 : ℂ), (E : ℂ)]) β Φ ∧
      ¬ IsThermalOperation (Matrix.diagonal ![(0 : ℂ), (E : ℂ)]) β Φ := by
  sorry

/--
Classical (energy-diagonal) equivalence [Ja00, HO13, FOR15]: for a diagonal Hamiltonian
$H = \operatorname{diag}(E_0, \dots, E_d)$ and energy-diagonal density matrices $\rho, \sigma$,
there exists a Gibbs-preserving quantum channel mapping $\rho$ to $\sigma$ if and only if $\sigma$
lies in the closure of thermal operations applied to $\rho$ (governed by thermomajorization).
-/
@[category research solved, AMS 15 47 81]
theorem gibbs_preserving_vs_thermal_operations.variants.diagonal_states
    (d : ℕ) (E : Fin (d + 1) → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (p q : Fin (d + 1) → ℂ)
    (hp : IsDensityMatrix (Matrix.diagonal p)) (hq : IsDensityMatrix (Matrix.diagonal q)) :
    (∃ Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ,
        IsGibbsPreserving (Matrix.diagonal (fun i => (E i : ℂ))) β Φ ∧
        Φ (Matrix.diagonal p) = Matrix.diagonal q) ↔
      (∀ ε : ℝ, 0 < ε →
        ∃ Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ,
          IsThermalOperation (Matrix.diagonal (fun i => (E i : ℂ))) β Ψ ∧
          traceNorm (Ψ (Matrix.diagonal p) - Matrix.diagonal q) < ε) := by
  sorry

/--
Trivial-Hamiltonian separation [LS93, HM11]: even when $H = 0$ (where every channel is trivially
time-covariant and Gibbs-preserving channels coincide with unital channels), not every unital
quantum channel is a noisy operation.
-/
@[category research solved, AMS 15 47 81]
theorem gibbs_preserving_vs_thermal_operations.variants.unital_not_noisy :
    ¬ ∀ (d : ℕ) (Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ]
          Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ),
      IsGibbsPreserving (0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) 0 Φ →
      IsNoisyOperation Φ := by
  sorry

/--
Tajima and Takagi [TT25]: can every Gibbs-preserving channel be implemented *exactly*
($\varepsilon = 0$) by a thermal operation aided by some finite-dimensional auxiliary resource
state $(H_A, \omega_A)$?

No. There exist Gibbs-preserving channels requiring an infinite amount of quantum coherence, so no
finite-dimensional auxiliary resource suffices for exact implementation.
-/
@[category research solved, question, AMS 15 47 81]
theorem gibbs_preserving_vs_thermal_operations.variants.exact_finite_resource :
    ¬ ∀ (d : ℕ) (H_S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (β : ℝ)
        (Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ]
          Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ),
      H_S.IsHermitian → 0 ≤ β → IsGibbsPreserving H_S β Φ →
      ∃ (m : ℕ) (H_A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
        (ω_A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
        IsApproxThermalImplementableWith H_S β Φ H_A ω_A 0 := by
  sorry

def gibbs_preserving_vs_thermal_operations.variants.min_aux_dim.answer
    {d : ℕ} (H_S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (β : ℝ)
    (Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (ε : ℝ) : ℕ :=
  sorry

/--
**Open Quantum Problem 46, minimal one-shot auxiliary resource dimension.**
For a finite-dimensional system with Hermitian Hamiltonian $H_S$, inverse temperature $\beta \ge 0$,
Gibbs-preserving quantum channel $\Phi$, and diamond-norm accuracy $\varepsilon > 0$, what is the
minimal auxiliary Hilbert-space dimension required to $\varepsilon$-approximately implement $\Phi$
using thermal operations?
-/
@[category research open, question value, AMS 15 47 81]
theorem gibbs_preserving_vs_thermal_operations.variants.min_aux_dim
    {d : ℕ} (H_S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (hS : H_S.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β)
    (Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (hΦ : IsGibbsPreserving H_S β Φ) (ε : ℝ) (hε : 0 < ε) :
    minAuxDimension H_S β Φ ε =
      gibbs_preserving_vs_thermal_operations.variants.min_aux_dim.answer H_S β Φ ε := by
  sorry

end ResearchProblems

end

end OpenQuantumProblem46
