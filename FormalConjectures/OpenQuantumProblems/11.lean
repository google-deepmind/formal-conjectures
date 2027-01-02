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
# Open Quantum Problem 11: Continuity of the quantum channel capacity

**Problem:** Are the operational capacities of a noisy quantum communication channel (such as the
quantum capacity $Q(\Phi)$ and the classical capacity $C(\Phi)$) continuous functions of the
channel with respect to the diamond norm?

A quantum channel $\Phi : M_{d_A}(\mathbb{C}) \to M_{d_B}(\mathbb{C})$ is a completely positive
trace-preserving (CPTP) linear map. By the Lloyd–Shor–Devetak (LSD) theorem [Ll97, De05], its
quantum capacity is given by the regularized coherent information
$$Q(\Phi) = \lim_{k \to \infty} \frac{1}{k} Q^{(1)}(\Phi^{\otimes k}), \qquad
Q^{(1)}(\Phi) = \sup_{\rho_{RA}} \bigl(S(\omega_B) - S(\omega_{RB})\bigr),$$
where $\omega_{RB} = (\operatorname{id}_R \otimes \Phi)(\rho_{RA})$ and
$S(\rho) = -\operatorname{tr}(\rho \log \rho)$ is the von Neumann entropy. Similarly, by the
Holevo–Schumacher–Westmoreland (HSW) theorem [Ho98], its classical capacity is given by the
regularized Holevo information
$$C(\Phi) = \lim_{k \to \infty} \frac{1}{k} \chi(\Phi^{\otimes k}), \qquad
\chi(\Phi) = \sup_{\{p_x, \rho_x\}}
  \Bigl(S\Bigl(\sum_x p_x \Phi(\rho_x)\Bigr) - \sum_x p_x S(\Phi(\rho_x))\Bigr).$$

Because these formulas require an asymptotic regularization over $k \to \infty$ channel uses, and
two nearby channels $\Phi, \Psi$ can become distinguishable in $k$-copy diamond norm as $k$ grows,
continuity of $Q$ and $C$ is nontrivial.

**Solution:** Leung and Smith [LS09] settled the problem affirmatively for all channels with
finite output dimension $d_B$. Using a telescoping argument together with the Alicki–Fannes
inequality [AF04], they proved that for any quantum channels
$\Phi, \Psi : M_{d_A}(\mathbb{C}) \to M_{d_B}(\mathbb{C})$ with
$\|\Phi - \Psi\|_\diamond \le \varepsilon \le 1$,
$$|Q(\Phi) - Q(\Psi)| \le 8 \varepsilon \log d_B + 4 h(\varepsilon), \qquad
|C(\Phi) - C(\Psi)| \le 8 \varepsilon \log d_B + 4 h(\varepsilon),$$
where $h(\varepsilon) = -\varepsilon \log \varepsilon - (1 - \varepsilon) \log(1 - \varepsilon)$
is the binary entropy. Note that the modulus of continuity depends only on the output dimension
$d_B$ and not on the input dimension $d_A$; Leung and Smith also showed that finite output
dimension is essential, as capacities can be discontinuous for infinite-dimensional output spaces.
Tighter quantitative bounds were subsequently established via the Alicki–Fannes–Winter method
[Wi16] and extended to energy-constrained infinite-dimensional channels by Shirokov [Sh19].

Here we measure entropy in nats (using the natural logarithm `Real.log` and `Real.negMulLog`,
matching `OpenQuantumProblem45`); dividing both sides by $\log 2$ recovers the base-$2$
formulation of [LS09].

*References:*
- Open Quantum Problems, Problem 11:
  <https://oqp.iqoqi.oeaw.ac.at/continuity-of-the-quantum-channel-capacity>
- Formal Conjectures issue #3417:
  <https://github.com/google-deepmind/formal-conjectures/issues/3417>
- [KW05] O. Krüger and R. F. Werner (eds.), *Some open problems in quantum information theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166) (2005).
- [LS09] D. Leung and G. Smith, *Continuity of quantum channel capacities*,
  Commun. Math. Phys. 292, 201–215 (2009), [arXiv:0810.4931](https://arxiv.org/abs/0810.4931).
- [Ll97] S. Lloyd, *Capacity of the noisy quantum channel*,
  Phys. Rev. A 55, 1613–1622 (1997),
  [arXiv:quant-ph/9604015](https://arxiv.org/abs/quant-ph/9604015).
- [Ho98] A. S. Holevo, *The capacity of the quantum channel with general signal states*,
  IEEE Trans. Inf. Theory 44, 269–273 (1998),
  [arXiv:quant-ph/9611023](https://arxiv.org/abs/quant-ph/9611023).
- [De05] I. Devetak, *The private classical capacity and quantum capacity of a quantum channel*,
  IEEE Trans. Inf. Theory 51, 44–55 (2005),
  [arXiv:quant-ph/0304127](https://arxiv.org/abs/quant-ph/0304127).
- [AF04] R. Alicki and M. Fannes, *Continuity of quantum conditional information*,
  J. Phys. A: Math. Gen. 37, L55–L57 (2004),
  [arXiv:quant-ph/0312081](https://arxiv.org/abs/quant-ph/0312081).
- [Sh06] M. E. Shirokov, *The Holevo capacity of infinite dimensional channels and the additivity
  problem*, Commun. Math. Phys. 262, 137–159 (2006),
  [arXiv:quant-ph/0408009](https://arxiv.org/abs/quant-ph/0408009).
- [Wi16] A. Winter, *Tight uniform continuity bounds for quantum entropies: conditional entropy,
  relative entropy distance and energy constraints*, Commun. Math. Phys. 347, 291–313 (2016),
  [arXiv:1507.07775](https://arxiv.org/abs/1507.07775).
- [Sh19] M. E. Shirokov, *Uniform continuity bounds for information characteristics of quantum
  channels depending on input dimension and on input energy*, J. Phys. A: Math. Theor. 52,
  014001 (2019), [arXiv:1610.08870](https://arxiv.org/abs/1610.08870).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem11

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial trace $\operatorname{tr}_1$ over the first tensor factor. -/
def partialTraceLeft {n m : Type*} [Fintype n] (X : Matrix (n × m) (n × m) ℂ) : Matrix m m ℂ :=
  fun i j => ∑ r : n, X (r, i) (r, j)

/-- The Choi matrix of a linear map $\Phi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$, whose
$(i, j)$ block is $\Phi(E_{ij})$. -/
def choiMatrix {n m : Type*} [DecidableEq n] (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    Matrix (n × m) (n × m) ℂ :=
  fun i j => Φ (Matrix.single i.1 j.1 1) i.2 j.2

/-- A linear map $\Phi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$ is a quantum channel if it is
completely positive (by Choi's theorem, its Choi matrix is positive semidefinite) and
trace-preserving. -/
def IsQuantumChannel {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop :=
  (choiMatrix Φ).PosSemidef ∧ ∀ X : Matrix n n ℂ, (Φ X).trace = X.trace

/-- The tensor product $\Phi \otimes \Psi$ of two linear maps on matrix algebras, determined on
product matrices by $(\Phi \otimes \Psi)(A \otimes B) = \Phi(A) \otimes \Psi(B)$. -/
def tensorChannel {n₁ n₂ m₁ m₂ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ)
    (Ψ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ) :
    Matrix (n₁ × n₂) (n₁ × n₂) ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ where
  toFun X := fun p q =>
    ∑ i₁ : n₁, ∑ j₁ : n₁, ∑ i₂ : n₂, ∑ j₂ : n₂,
      X (i₁, i₂) (j₁, j₂) * Φ (Matrix.single i₁ j₁ 1) p.1 q.1 * Ψ (Matrix.single i₂ j₂ 1) p.2 q.2
  map_add' X Y := by
    ext p q
    change ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂,
        (X (i₁, i₂) (j₁, j₂) + Y (i₁, i₂) (j₁, j₂)) *
          Φ (Matrix.single i₁ j₁ 1) p.1 q.1 * Ψ (Matrix.single i₂ j₂ 1) p.2 q.2 =
      (∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂,
        X (i₁, i₂) (j₁, j₂) * Φ (Matrix.single i₁ j₁ 1) p.1 q.1 *
          Ψ (Matrix.single i₂ j₂ 1) p.2 q.2) +
      (∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂,
        Y (i₁, i₂) (j₁, j₂) * Φ (Matrix.single i₁ j₁ 1) p.1 q.1 *
          Ψ (Matrix.single i₂ j₂ 1) p.2 q.2)
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext p q
    change ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂,
        (c * X (i₁, i₂) (j₁, j₂)) *
          Φ (Matrix.single i₁ j₁ 1) p.1 q.1 * Ψ (Matrix.single i₂ j₂ 1) p.2 q.2 =
      c * ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂,
        X (i₁, i₂) (j₁, j₂) * Φ (Matrix.single i₁ j₁ 1) p.1 q.1 * Ψ (Matrix.single i₂ j₂ 1) p.2 q.2
    simp [mul_assoc, Finset.mul_sum]

/-- The $k$-fold tensor power $\Phi^{\otimes k}$ of a linear map
$\Phi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$, acting on matrices indexed by `Fin k → n`. -/
def channelTensorPow {n m : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (k : ℕ) :
    Matrix (Fin k → n) (Fin k → n) ℂ →ₗ[ℂ] Matrix (Fin k → m) (Fin k → m) ℂ where
  toFun X := fun p q =>
    ∑ i : Fin k → n, ∑ j : Fin k → n,
      X i j * ∏ t : Fin k, Φ (Matrix.single (i t) (j t) 1) (p t) (q t)
  map_add' X Y := by
    ext p q
    change ∑ i, ∑ j, (X i j + Y i j) * ∏ t, Φ (Matrix.single (i t) (j t) 1) (p t) (q t) =
      (∑ i, ∑ j, X i j * ∏ t, Φ (Matrix.single (i t) (j t) 1) (p t) (q t)) +
      (∑ i, ∑ j, Y i j * ∏ t, Φ (Matrix.single (i t) (j t) 1) (p t) (q t))
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext p q
    change ∑ i, ∑ j, (c * X i j) * ∏ t, Φ (Matrix.single (i t) (j t) 1) (p t) (q t) =
      c * ∑ i, ∑ j, X i j * ∏ t, Φ (Matrix.single (i t) (j t) 1) (p t) (q t)
    simp [mul_assoc, Finset.mul_sum]

/-- The replacement (constant-output) channel $X \mapsto (\operatorname{tr} X)\,\sigma$. -/
def replacementChannel {n m : Type*} [Fintype n] (σ : Matrix m m ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := X.trace • σ
  map_add' X Y := by simp [Matrix.trace_add, add_smul]
  map_smul' c X := by simp [Matrix.trace_smul, mul_smul]

/-- The trace norm (Schatten $1$-norm) $\|X\|_1 = \operatorname{tr}\sqrt{X^\dagger X}$. -/
noncomputable def traceNorm {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : ℝ :=
  (cfc Real.sqrt (Xᴴ * X)).trace.re

/-- The diamond norm
$\|\Phi\|_\diamond = \sup_{\|X\|_1 \le 1} \|(\operatorname{id}_n \otimes \Phi)(X)\|_1$
of a linear map $\Phi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$, matching the convention of
Leung–Smith [LS09] (without a factor of $1/2$). By Watrous's theorem, a reference system of the
same dimension as the input suffices to attain the supremum over all finite-dimensional
reference systems. -/
noncomputable def diamondNorm {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : ℝ :=
  sSup { traceNorm (tensorChannel (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) Φ X) |
    (X : Matrix (n × n) (n × n) ℂ) (_ : traceNorm X ≤ 1) }

/-- The von Neumann entropy $S(\rho) = -\operatorname{tr}(\rho \log \rho)$ in nats, given by the
continuous functional calculus for $x \mapsto -x \log x$. -/
noncomputable def vonNeumannEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) : ℝ :=
  (cfc Real.negMulLog ρ).trace.re

/-- The binary entropy
$h(\varepsilon) = -\varepsilon \log \varepsilon - (1 - \varepsilon)\log(1 - \varepsilon)$
in nats. -/
noncomputable def binaryEntropy (ε : ℝ) : ℝ :=
  Real.negMulLog ε + Real.negMulLog (1 - ε)

/-- The coherent information $I_c(\Phi, \rho_{RA}) = S(\omega_B) - S(\omega_{RB})$ of a channel
$\Phi$ on a bipartite input state $\rho_{RA}$, where
$\omega_{RB} = (\operatorname{id}_R \otimes \Phi)(\rho_{RA})$. -/
noncomputable def stateCoherentInformation {r n m : Type*}
    [Fintype r] [Fintype n] [Fintype m] [DecidableEq r] [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (ρ : Matrix (r × n) (r × n) ℂ) : ℝ :=
  let ω := tensorChannel (LinearMap.id : Matrix r r ℂ →ₗ[ℂ] Matrix r r ℂ) Φ ρ
  vonNeumannEntropy (partialTraceLeft ω) - vonNeumannEntropy ω

/-- The single-letter coherent information $Q^{(1)}(\Phi) = \sup_{\rho_{RA}} I_c(\Phi, \rho_{RA})$
of a quantum channel $\Phi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$. Since coherent information is
convex in the input state and every pure state on $R \otimes A$ has Schmidt rank at most $|n|$,
taking the reference system $R$ to match the input index type $n$ achieves the supremum over all
finite-dimensional reference systems. -/
noncomputable def coherentInformation {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : ℝ :=
  sSup { stateCoherentInformation Φ ρ |
    (ρ : Matrix (n × n) (n × n) ℂ) (_ : IsDensityMatrix ρ) }

/-- The quantum capacity $Q(\Phi) = \lim_{k \to \infty} \frac{1}{k} Q^{(1)}(\Phi^{\otimes k})$
of a quantum channel $\Phi$, given by the Lloyd–Shor–Devetak theorem [Ll97, De05]. -/
noncomputable def quantumCapacity {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : ℝ :=
  Filter.limUnder Filter.atTop fun k : ℕ =>
    coherentInformation (channelTensorPow Φ k) / (k : ℝ)

/-- The Holevo information
$\chi(\Phi) = \sup_{\{p_x, \rho_x\}}
  \bigl(S(\sum_x p_x \Phi(\rho_x)) - \sum_x p_x S(\Phi(\rho_x))\bigr)$
of a quantum channel $\Phi$, taking the supremum over all finite ensembles of input states. -/
noncomputable def holevoInformation {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : ℝ :=
  sSup { v : ℝ | ∃ (k : ℕ) (p : Fin k → ℝ) (ρ : Fin k → Matrix n n ℂ),
    (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ (∀ x, IsDensityMatrix (ρ x)) ∧
    v = vonNeumannEntropy (∑ x, p x • Φ (ρ x)) - ∑ x, p x * vonNeumannEntropy (Φ (ρ x)) }

/-- The classical capacity $C(\Phi) = \lim_{k \to \infty} \frac{1}{k} \chi(\Phi^{\otimes k})$
of a quantum channel $\Phi$, given by the Holevo–Schumacher–Westmoreland theorem [Ho98]. -/
noncomputable def classicalCapacity {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : ℝ :=
  Filter.limUnder Filter.atTop fun k : ℕ =>
    holevoInformation (channelTensorPow Φ k) / (k : ℝ)

/-! ### API and unit tests -/

/-- $\operatorname{tr}_1 (X \otimes Y) = (\operatorname{tr} X)\, Y$. -/
@[category test, AMS 15 81]
theorem partialTraceLeft_kronecker {n m : Type*} [Fintype n]
    (X : Matrix n n ℂ) (Y : Matrix m m ℂ) :
    partialTraceLeft (X ⊗ₖ Y) = X.trace • Y := by
  ext i j
  simp [partialTraceLeft, Matrix.trace, Finset.sum_mul]

/-- The projector onto a coordinate basis vector is a density matrix. -/
@[category API, AMS 15 81]
theorem isDensityMatrix_single {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι) :
    IsDensityMatrix (Matrix.single u u (1 : ℂ)) := by
  refine ⟨?_, Matrix.trace_single_eq_same _ _⟩
  rw [← Matrix.diagonal_single]
  exact Matrix.posSemidef_diagonal_iff.mpr fun j => by
    by_cases h : u = j <;> simp [h, eq_comm]

/-- The identity map on $M_n(\mathbb{C})$ is a quantum channel. -/
@[category API, AMS 15 47 81]
theorem isQuantumChannel_id {n : Type*} [Fintype n] [DecidableEq n] :
    IsQuantumChannel (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) := by
  refine ⟨?_, fun _ => rfl⟩
  let v : n × n → ℂ := fun p => if p.1 = p.2 then 1 else 0
  have h : choiMatrix (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) =
      Matrix.vecMulVec v (star v) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;>
      simp [choiMatrix, Matrix.vecMulVec, v, h1, h2]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star v

/-- A replacement channel $X \mapsto (\operatorname{tr} X)\,\sigma$ is a quantum channel whenever
$\sigma$ is a density matrix. -/
@[category API, AMS 15 47 81]
theorem isQuantumChannel_replacementChannel {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {σ : Matrix m m ℂ} (hσ : IsDensityMatrix σ) :
    IsQuantumChannel (replacementChannel (n := n) σ) := by
  refine ⟨?_, fun X => by simp [replacementChannel, Matrix.trace_smul, hσ.2]⟩
  have h : choiMatrix (replacementChannel (n := n) σ) = (1 : Matrix n n ℂ) ⊗ₖ σ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    by_cases hij : i₁ = j₁
    · subst hij
      simp [choiMatrix, replacementChannel, Matrix.trace_single_eq_same]
    · simp [choiMatrix, replacementChannel, hij, Ne.symm hij, Matrix.trace, Matrix.diag,
        Matrix.single_apply]
  rw [h]
  exact Matrix.PosSemidef.one.kronecker hσ.1

/-- The action of a linear map expressed via its Choi matrix. -/
@[category API, AMS 15 47 81]
theorem apply_eq_sum_choiMatrix {n m : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (X : Matrix n n ℂ) (x y : m) :
    Φ X x y = ∑ i : n, ∑ j : n, X i j * choiMatrix Φ (i, x) (j, y) := by
  have hX : X = ∑ i : n, ∑ j : n, X i j • Matrix.single i j (1 : ℂ) := by
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single X
  conv_lhs => rw [hX]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, choiMatrix]

open scoped MatrixOrder in
/-- A quantum channel maps positive semidefinite matrices to positive semidefinite matrices. -/
@[category API, AMS 15 47 81]
theorem IsQuantumChannel.posSemidef {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsQuantumChannel Φ)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) : (Φ ρ).PosSemidef := by
  have hHerm : (Φ ρ).IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, apply_eq_sum_choiMatrix, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hρH : star (ρ i j) = ρ j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hρ.isHermitian j) i
    have hCH : star (choiMatrix Φ (i, y) (j, x)) = choiMatrix Φ (j, x) (i, y) := by
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun hΦ.1.isHermitian (j, x)) (i, y)
    rw [hρH, hCH, mul_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun w => ?_⟩
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have hρij : ∀ i j, ρ i j = ∑ k : n, star (B k i) * B k j := fun i j => by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hB i) j
  have hquad : star w ⬝ᵥ (Φ ρ) *ᵥ w =
      ∑ k : n, star (fun p : n × m => B k p.1 * w p.2) ⬝ᵥ
        (choiMatrix Φ) *ᵥ (fun p : n × m => B k p.1 * w p.2) := by
    have hlhs : star w ⬝ᵥ (Φ ρ) *ᵥ w =
        ∑ k : n, ∑ i : n, ∑ x : m, ∑ j : n, ∑ y : m,
          star (B k i) * star (w x) * choiMatrix Φ (i, x) (j, y) * B k j * w y := by
      simp only [dotProduct, Matrix.mulVec, apply_eq_sum_choiMatrix, hρij, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul]
      calc
        ∑ x : m, ∑ y : m, ∑ i : n, ∑ j : n, ∑ k : n,
            star (w x) * (star (B k i) * B k j * choiMatrix Φ (i, x) (j, y) * w y)
          = ∑ x : m, ∑ y : m, ∑ i : n, ∑ k : n, ∑ j : n,
              star (w x) * (star (B k i) * B k j * choiMatrix Φ (i, x) (j, y) * w y) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x : m, ∑ y : m, ∑ k : n, ∑ i : n, ∑ j : n,
              star (w x) * (star (B k i) * B k j * choiMatrix Φ (i, x) (j, y) * w y) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x : m, ∑ k : n, ∑ y : m, ∑ i : n, ∑ j : n,
              star (w x) * (star (B k i) * B k j * choiMatrix Φ (i, x) (j, y) * w y) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : n, ∑ x : m, ∑ y : m, ∑ i : n, ∑ j : n,
              star (w x) * (star (B k i) * B k j * choiMatrix Φ (i, x) (j, y) * w y) :=
            Finset.sum_comm
        _ = ∑ k : n, ∑ x : m, ∑ i : n, ∑ y : m, ∑ j : n,
              star (w x) * (star (B k i) * B k j * choiMatrix Φ (i, x) (j, y) * w y) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : n, ∑ i : n, ∑ x : m, ∑ y : m, ∑ j : n,
              star (w x) * (star (B k i) * B k j * choiMatrix Φ (i, x) (j, y) * w y) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : n, ∑ i : n, ∑ x : m, ∑ j : n, ∑ y : m,
              star (w x) * (star (B k i) * B k j * choiMatrix Φ (i, x) (j, y) * w y) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : n, ∑ i : n, ∑ x : m, ∑ j : n, ∑ y : m,
              star (B k i) * star (w x) * choiMatrix Φ (i, x) (j, y) * B k j * w y := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
    rw [hlhs]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, star_mul',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hquad]
  exact Finset.sum_nonneg fun k _ =>
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΦ.1).2 _

/-- A quantum channel maps density matrices to density matrices. -/
@[category API, AMS 15 47 81]
theorem IsQuantumChannel.isDensityMatrix {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsQuantumChannel Φ)
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) : IsDensityMatrix (Φ ρ) :=
  ⟨hΦ.posSemidef hρ.1, by rw [hΦ.2, hρ.2]⟩

/-- $(\Phi \otimes \Psi)(A \otimes B) = \Phi(A) \otimes \Psi(B)$. -/
@[category test, AMS 15 47 81]
theorem tensorChannel_kronecker {n₁ n₂ m₁ m₂ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ)
    (Ψ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ)
    (A : Matrix n₁ n₁ ℂ) (B : Matrix n₂ n₂ ℂ) :
    tensorChannel Φ Ψ (A ⊗ₖ B) = Φ A ⊗ₖ Ψ B := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  change ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂,
      (A i₁ j₁ * B i₂ j₂) * Φ (Matrix.single i₁ j₁ 1) p₁ q₁ * Ψ (Matrix.single i₂ j₂ 1) p₂ q₂ =
    Φ A p₁ q₁ * Ψ B p₂ q₂
  rw [apply_eq_sum_choiMatrix Φ A p₁ q₁, apply_eq_sum_choiMatrix Ψ B p₂ q₂]
  simp only [choiMatrix]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => by ring

/-- The tensor product of two identity channels is the identity channel. -/
@[category API, AMS 15 47 81]
theorem tensorChannel_id_id {n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] :
    tensorChannel (LinearMap.id : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ)
      (LinearMap.id : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) = LinearMap.id := by
  ext X ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  change ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂,
      X (i₁, i₂) (j₁, j₂) * Matrix.single i₁ j₁ (1 : ℂ) p₁ q₁ *
        Matrix.single i₂ j₂ (1 : ℂ) p₂ q₂ = X (p₁, p₂) (q₁, q₂)
  simp [Matrix.single_apply, mul_ite, ite_and]

/-- The $k$-fold tensor power of the identity channel is the identity channel. -/
@[category test, AMS 15 47 81]
theorem channelTensorPow_id {n : Type*} [Fintype n] [DecidableEq n] (k : ℕ) :
    channelTensorPow (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) k = LinearMap.id := by
  ext X p q
  have hprod : ∀ i j : Fin k → n,
      (∏ t : Fin k, Matrix.single (i t) (j t) (1 : ℂ) (p t) (q t)) =
        if i = p ∧ j = q then 1 else 0 := fun i j => by
    by_cases h : i = p ∧ j = q
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp only [h, ↓reduceIte]
      apply Finset.prod_eq_zero_iff.mpr
      by_contra hne
      push Not at hne
      apply h
      constructor <;> ext t
      · exact (by simpa [Matrix.single_apply] using hne t (Finset.mem_univ t) :
          i t = p t ∧ j t = q t).1
      · exact (by simpa [Matrix.single_apply] using hne t (Finset.mem_univ t) :
          i t = p t ∧ j t = q t).2
  change ∑ i, ∑ j, X i j * ∏ t, Matrix.single (i t) (j t) (1 : ℂ) (p t) (q t) = X p q
  simp [hprod, ite_and]

/-- On a product matrix $\bigotimes_t A_t$, $\Phi^{\otimes k}$ acts factorwise as
$\bigotimes_t \Phi(A_t)$. -/
@[category API, AMS 15 47 81]
theorem channelTensorPow_product {n m : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (k : ℕ) (A : Fin k → Matrix n n ℂ) :
    channelTensorPow Φ k (fun i j => ∏ t : Fin k, A t (i t) (j t)) =
      fun p q => ∏ t : Fin k, Φ (A t) (p t) (q t) := by
  ext p q
  change ∑ i : Fin k → n, ∑ j : Fin k → n,
      (∏ t : Fin k, A t (i t) (j t)) *
        ∏ t : Fin k, Φ (Matrix.single (i t) (j t) 1) (p t) (q t) =
    ∏ t : Fin k, Φ (A t) (p t) (q t)
  calc
    ∑ i : Fin k → n, ∑ j : Fin k → n,
        (∏ t : Fin k, A t (i t) (j t)) *
          ∏ t : Fin k, Φ (Matrix.single (i t) (j t) 1) (p t) (q t)
      = ∑ i : Fin k → n, ∑ j : Fin k → n,
          ∏ t : Fin k, A t (i t) (j t) * Φ (Matrix.single (i t) (j t) 1) (p t) (q t) := by
        simp_rw [← Finset.prod_mul_distrib]
    _ = ∑ i : Fin k → n, ∏ t : Fin k,
          ∑ b : n, A t (i t) b * Φ (Matrix.single (i t) b 1) (p t) (q t) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.prod_sum]
    _ = ∏ t : Fin k, ∑ a : n, ∑ b : n, A t a b * Φ (Matrix.single a b 1) (p t) (q t) := by
        rw [Fintype.prod_sum]
    _ = ∏ t : Fin k, Φ (A t) (p t) (q t) := by
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [apply_eq_sum_choiMatrix]
        rfl

/-- The $k$-fold tensor power of a replacement channel is again a replacement channel. -/
@[category API, AMS 15 47 81]
theorem channelTensorPow_replacementChannel {n m : Type*} [Fintype n] [DecidableEq n]
    (σ : Matrix m m ℂ) (k : ℕ) :
    channelTensorPow (replacementChannel (n := n) σ) k =
      replacementChannel (Matrix.of fun p q => ∏ t : Fin k, σ (p t) (q t)) := by
  ext X p q
  have htr : ∀ a b : n, (Matrix.single a b (1 : ℂ)).trace = if a = b then 1 else 0 := fun a b => by
    by_cases h : a = b
    · subst h
      simp [Matrix.trace_single_eq_same]
    · simp [Matrix.trace, Matrix.diag, Matrix.single_apply, h, Ne.symm h]
  have hprod : ∀ i j : Fin k → n,
      (∏ t : Fin k, (Matrix.single (i t) (j t) (1 : ℂ)).trace * σ (p t) (q t)) =
        (if i = j then 1 else 0) * ∏ t : Fin k, σ (p t) (q t) := fun i j => by
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases h : i = j
    · subst h
      simp [htr]
    · simp only [h, ↓reduceIte]
      apply Finset.prod_eq_zero_iff.mpr
      by_contra hne
      push Not at hne
      apply h
      ext t
      simpa [htr] using hne t (Finset.mem_univ t)
  change ∑ i, ∑ j, X i j * ∏ t, ((Matrix.single (i t) (j t) (1 : ℂ)).trace * σ (p t) (q t)) =
    X.trace * ∏ t, σ (p t) (q t)
  simp_rw [hprod]
  simp [Matrix.trace, Matrix.diag, Finset.sum_mul]

/-- The trace norm of the zero matrix is `0`. -/
@[category test, AMS 15 47]
theorem traceNorm_zero {n : Type*} [Fintype n] [DecidableEq n] :
    traceNorm (0 : Matrix n n ℂ) = 0 := by
  simp [traceNorm]

open scoped MatrixOrder in
/-- The trace norm is nonnegative. -/
@[category API, AMS 15 47]
theorem traceNorm_nonneg {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    0 ≤ traceNorm X := by
  have hpsd : (cfc Real.sqrt (Xᴴ * X)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp
      (cfc_nonneg (R := ℝ) (a := Xᴴ * X) fun x _ => Real.sqrt_nonneg x)
  exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1

open scoped MatrixOrder in
/-- For a positive semidefinite matrix $\rho$,
$\|\rho\|_1 = \operatorname{Re}(\operatorname{tr} \rho)$. -/
@[category API, AMS 15 47 81]
theorem traceNorm_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) : traceNorm ρ = ρ.trace.re := by
  have hsq : ρᴴ * ρ = ρ ^ 2 := by rw [hρ.isHermitian.eq, sq]
  have hcfc : cfc Real.sqrt (ρ ^ 2) = ρ := by
    have h1 : cfc (fun x : ℝ => x ^ 2) ρ = ρ ^ 2 := cfc_pow_id (R := ℝ) ρ 2
    rw [← h1, ← cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) ρ]
    have hcongr : cfc (Real.sqrt ∘ fun x : ℝ => x ^ 2) ρ = cfc (id : ℝ → ℝ) ρ := by
      refine cfc_congr fun x hx => ?_
      have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hρ.nonneg hx
      simp [Real.sqrt_sq hx0]
    rw [hcongr, cfc_id ℝ ρ]
  simp [traceNorm, hsq, hcfc]

/-- Every density matrix has trace norm `1`. -/
@[category test, AMS 15 47 81]
theorem traceNorm_of_isDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) : traceNorm ρ = 1 := by
  rw [traceNorm_of_posSemidef hρ.1, hρ.2]
  simp

/-- The diamond norm of the zero map is `0`. -/
@[category test, AMS 15 47 81]
theorem diamondNorm_zero {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] :
    diamondNorm (0 : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) = 0 := by
  have hzero : ∀ X : Matrix (n × n) (n × n) ℂ,
      tensorChannel (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
        (0 : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) X = 0 := fun X => by
    ext p q
    change ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂,
      X (i₁, i₂) (j₁, j₂) * Matrix.single i₁ j₁ (1 : ℂ) p.1 q.1 * (0 : Matrix m m ℂ) p.2 q.2 = 0
    simp
  have hset : { traceNorm (tensorChannel (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
        (0 : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) X) |
      (X : Matrix (n × n) (n × n) ℂ) (_ : traceNorm X ≤ 1) } = {0} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨X, _, rfl⟩
      rw [hzero X, traceNorm_zero]
    · rintro rfl
      exact ⟨0, by simp [traceNorm_zero], by rw [hzero 0, traceNorm_zero]⟩
  rw [diamondNorm, hset, csSup_singleton]

/-- The diamond norm of the identity channel on a nonempty system is `1`. -/
@[category test, AMS 15 47 81]
theorem diamondNorm_id {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    diamondNorm (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) = 1 := by
  rw [diamondNorm]
  simp_rw [tensorChannel_id_id, LinearMap.id_apply]
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨0, 0, by simp [traceNorm_zero], traceNorm_zero⟩
    · rintro y ⟨X, hX, rfl⟩
      exact hX
  · obtain ⟨a⟩ := ‹Nonempty n›
    refine le_csSup ?_ ?_
    · refine ⟨1, ?_⟩
      rintro y ⟨X, hX, rfl⟩
      exact hX
    · refine ⟨Matrix.single (a, a) (a, a) 1, ?_, ?_⟩
      · rw [traceNorm_of_isDensityMatrix (isDensityMatrix_single (a, a))]
      · exact traceNorm_of_isDensityMatrix (isDensityMatrix_single (a, a))

/-- The binary entropy vanishes at `0` and `1` and is nonnegative on `[0, 1]`. -/
@[category test, AMS 94]
theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

@[category test, AMS 94]
theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

@[category API, AMS 94]
theorem binaryEntropy_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : 0 ≤ binaryEntropy ε :=
  add_nonneg (Real.negMulLog_nonneg h0 h1) (Real.negMulLog_nonneg (by linarith) (by linarith))

/-- A replacement channel has zero Holevo information. -/
@[category test, AMS 15 81 94]
theorem holevoInformation_replacementChannel {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Nonempty n]
    (σ : Matrix m m ℂ) : holevoInformation (replacementChannel (n := n) σ) = 0 := by
  have hset : { v : ℝ | ∃ (k : ℕ) (p : Fin k → ℝ) (ρ : Fin k → Matrix n n ℂ),
      (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ (∀ x, IsDensityMatrix (ρ x)) ∧
      v = vonNeumannEntropy (∑ x, p x • replacementChannel (n := n) σ (ρ x)) -
        ∑ x, p x * vonNeumannEntropy (replacementChannel (n := n) σ (ρ x)) } = {0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, p, ρ, _, hsum, hρ, rfl⟩
      have hrep : ∀ x, replacementChannel (n := n) σ (ρ x) = σ := fun x => by
        simp [replacementChannel, (hρ x).2]
      simp_rw [hrep]
      rw [← Finset.sum_smul, ← Finset.sum_mul, hsum, one_smul, one_mul, sub_self]
    · rintro rfl
      obtain ⟨a⟩ := ‹Nonempty n›
      refine ⟨1, fun _ => 1, fun _ => Matrix.single a a 1, fun _ => zero_le_one, by simp,
        fun _ => isDensityMatrix_single a, by simp⟩
  rw [holevoInformation, hset, csSup_singleton]

/-- A replacement channel has zero classical capacity. -/
@[category test, AMS 15 81 94]
theorem classicalCapacity_replacementChannel {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Nonempty n]
    (σ : Matrix m m ℂ) : classicalCapacity (replacementChannel (n := n) σ) = 0 := by
  unfold classicalCapacity
  have hzero : (fun k : ℕ =>
      holevoInformation (channelTensorPow (replacementChannel (n := n) σ) k) / (k : ℝ)) =
      fun _ => 0 := by
    ext k
    rw [channelTensorPow_replacementChannel, holevoInformation_replacementChannel, zero_div]
  rw [hzero]
  exact tendsto_const_nhds.limUnder_eq

/-! ### Main theorems -/

/--
**Open Quantum Problem 11: Continuity of the quantum channel capacity.**
Is the quantum capacity $Q(\Phi)$ of a quantum channel $\Phi : M_{d_A}(\mathbb{C}) \to
M_{d_B}(\mathbb{C})$ with finite input and output dimensions continuous with respect to the
diamond norm?

Yes. Leung and Smith [LS09, Section 4] proved that $Q$ is uniformly continuous in the diamond norm
whenever the output dimension $d_B$ is finite, with a modulus of continuity depending only on
$d_B$ (and not on the input dimension $d_A$).
-/
@[category research solved, question, AMS 15 47 81 94]
theorem continuity_of_quantum_channel_capacity :
    ∀ (dB : ℕ) (η : ℝ), 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ (dA : ℕ) (Φ Ψ : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin dB) (Fin dB) ℂ),
        IsQuantumChannel Φ → IsQuantumChannel Ψ →
        diamondNorm (Φ - Ψ) < δ →
        |quantumCapacity Φ - quantumCapacity Ψ| < η := by
  sorry

/--
Quantitative Leung–Smith continuity bound for the quantum capacity [LS09, Section 4]:
for any quantum channels $\Phi, \Psi : M_{d_A}(\mathbb{C}) \to M_{d_B}(\mathbb{C})$ with
$\|\Phi - \Psi\|_\diamond \le \varepsilon \le 1$,
$$|Q(\Phi) - Q(\Psi)| \le 8 \varepsilon \log d_B + 4 h(\varepsilon),$$
where $h(\varepsilon) = -\varepsilon \log \varepsilon - (1 - \varepsilon)\log(1 - \varepsilon)$.
-/
@[category research solved, AMS 15 47 81 94]
theorem continuity_of_quantum_channel_capacity.variants.leung_smith_bound :
    ∀ (dA dB : ℕ) (Φ Ψ : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin dB) (Fin dB) ℂ)
      (ε : ℝ), IsQuantumChannel Φ → IsQuantumChannel Ψ →
      0 ≤ ε → ε ≤ 1 → diamondNorm (Φ - Ψ) ≤ ε →
      |quantumCapacity Φ - quantumCapacity Ψ| ≤
        8 * ε * Real.log dB + 4 * binaryEntropy ε := by
  sorry

/--
Continuity of the classical capacity $C(\Phi)$ in the diamond norm for channels with finite
output dimension $d_B$ [LS09, Section 4], with the quantitative Leung–Smith bound
$|C(\Phi) - C(\Psi)| \le 8 \varepsilon \log d_B + 4 h(\varepsilon)$ whenever
$\|\Phi - \Psi\|_\diamond \le \varepsilon \le 1$.
-/
@[category research solved, AMS 15 47 81 94]
theorem continuity_of_quantum_channel_capacity.variants.classical_capacity :
    ∀ (dA dB : ℕ) (Φ Ψ : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin dB) (Fin dB) ℂ)
      (ε : ℝ), IsQuantumChannel Φ → IsQuantumChannel Ψ →
      0 ≤ ε → ε ≤ 1 → diamondNorm (Φ - Ψ) ≤ ε →
      |classicalCapacity Φ - classicalCapacity Ψ| ≤
        8 * ε * Real.log dB + 4 * binaryEntropy ε := by
  sorry

end OpenQuantumProblem11
