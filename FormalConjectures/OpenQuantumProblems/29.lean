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
# Open Quantum Problem 29: Entanglement of formation for Gaussian states

**Problem:** For a bipartite bosonic Gaussian state $\rho$ on $n_A + n_B$ modes, does the
entanglement of formation $E_F(\rho)$ equal the Gaussian entanglement of formation $E_G(\rho)$?

For a bipartite quantum state $\rho$ on $\mathcal{H}_A \otimes \mathcal{H}_B$, the entanglement of
formation is the convex roof of the pure-state entropy of entanglement,
$$E_F(\rho) := \inf_{\mu} \int S\bigl(\operatorname{Tr}_B |\psi\rangle\langle\psi|\bigr)
\, d\mu(\psi),$$
taken over all Borel probability measures $\mu$ on unit vectors with barycenter $\rho$, where
$S(\sigma) = -\operatorname{Tr}(\sigma \log \sigma)$ is the von Neumann entropy [Uh98, Sh08].
(Changing the base of the logarithm from natural log to $\log_2$ merely scales all entropies by a
constant factor; we use natural logarithms throughout.) For states with finite local entropy—in
particular, all Gaussian states—discrete countable ensembles and Borel probability measures yield
the same infimum [Sh08, Section 8].

Restricting the infimum to decompositions supported on pure Gaussian states yields the *Gaussian
entanglement of formation* $E_G(\rho)$ [WGKWC04]. Wolf, Giedke, Krüger, Werner and Cirac
[WGKWC04, Proposition 1] showed that an optimal Gaussian decomposition can always be taken to
consist of phase-space translates of a single pure Gaussian state with Gaussian weights, reducing
$E_G(\rho)$ to the covariance-matrix optimization
$$E_G(\rho) = \inf\bigl\{ S_{\mathrm{Gauss}}(\gamma_{p,A}) : \gamma_p \le \gamma,\;
\gamma_p \text{ pure Gaussian} \bigr\}.$$
Open Quantum Problem 29 asks whether $E_F(\rho) = E_G(\rho)$ for every bipartite Gaussian state
$\rho$ [KW05, Problem 29].

Partial results:
- Giedke, Wolf, Krüger, Werner and Cirac [GWKWC03, Proposition 2] proved $E_F(\rho) = E_G(\rho)$
  for all symmetric two-mode Gaussian states and obtained an explicit closed-form formula in terms
  of the standard-form covariance matrix parameters.
- Removing the symmetry assumption for general two-mode Gaussian states was studied in
  [IS08, MM08, AA15]; the Open Quantum Problems page cites [AA15] (relying on [GWKWC03, IS08] and
  noting a gap in [MM08]) as resolving the two-mode case, while the general multimode problem
  remains open.

*References:*
- Open Quantum Problems, Problem 29:
  <https://oqp.iqoqi.oeaw.ac.at/entanglement-of-formation-for-gaussian-states>
- Formal Conjectures issue #3446:
  <https://github.com/google-deepmind/formal-conjectures/issues/3446>
- [KW05] O. Krüger and R. F. Werner, *Some open problems in quantum information theory*
  (Problem 29), [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166).
- [Uh98] A. Uhlmann, *Entropy and optimal decompositions of states relative to a maximal
  commutative subalgebra*, Open Syst. Inf. Dyn. 5, 209–228 (1998),
  [arXiv:quant-ph/9704017](https://arxiv.org/abs/quant-ph/9704017).
- [Sh08] M. E. Shirokov, *On properties of quantum channels related to their classical capacity*,
  Theory Probab. Appl. 52, 250–276 (2008),
  [arXiv:quant-ph/0411091](https://arxiv.org/abs/quant-ph/0411091).
- [GWKWC03] G. Giedke, M. M. Wolf, O. Krüger, R. F. Werner and J. I. Cirac,
  *Entanglement of formation for symmetric Gaussian states*, Phys. Rev. Lett. 91, 107901 (2003),
  [arXiv:quant-ph/0304042](https://arxiv.org/abs/quant-ph/0304042).
- [WGKWC04] M. M. Wolf, G. Giedke, O. Krüger, R. F. Werner and J. I. Cirac,
  *Gaussian entanglement of formation*, Phys. Rev. A 69, 052320 (2004),
  [arXiv:quant-ph/0306177](https://arxiv.org/abs/quant-ph/0306177).
- [IS08] J. Solomon Ivan and R. Simon, *Entanglement of formation for Gaussian states*,
  [arXiv:0808.1658](https://arxiv.org/abs/0808.1658).
- [MM08] P. Marian and T. A. Marian, *Entanglement of formation for an arbitrary two-mode Gaussian
  state*, Phys. Rev. Lett. 101, 220403 (2008),
  [arXiv:0809.0321](https://arxiv.org/abs/0809.0321).
- [AA15] Y. Akbari-Kourbolagh and H. Alijanzadeh-Boura,
  *On the entanglement of formation of two-mode Gaussian states: a compact form*,
  Quantum Inf. Process. 14, 4179–4199 (2015),
  [arXiv:1402.3321](https://arxiv.org/abs/1402.3321).
-/

@[expose] public section

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory

namespace OpenQuantumProblem29

section Symplectic

variable {m mA mB : Type*}

/-- The canonical symplectic form $\Omega = \bigoplus_{k \in m} \begin{pmatrix} 0 & 1 \\ -1 & 0
\end{pmatrix}$ on the $2|m|$-dimensional phase space indexed by `m × Fin 2` (position `0` and
momentum `1` for each bosonic mode). -/
def symplecticForm (m : Type*) [DecidableEq m] : Matrix (m × Fin 2) (m × Fin 2) ℝ :=
  fun i j =>
    if i.1 = j.1 then
      if i.2 = 0 ∧ j.2 = 1 then 1 else if i.2 = 1 ∧ j.2 = 0 then -1 else 0
    else 0

/-- A real matrix $S$ is symplectic if $S \Omega S^\intercal = \Omega$. -/
def IsSymplectic [Fintype m] [DecidableEq m] (S : Matrix (m × Fin 2) (m × Fin 2) ℝ) : Prop :=
  S * symplecticForm m * Sᵀ = symplecticForm m

/-- A real $2|m| \times 2|m|$ matrix $\gamma$ is a valid quantum covariance matrix (in the
convention $[R_k, R_l] = i \Omega_{kl}$ and $\gamma_{kl} = \operatorname{Tr}(\rho \{R_k - d_k,
R_l - d_l\}_+)$ of [GWKWC03, WGKWC04]) if it satisfies the Heisenberg uncertainty relation
$\gamma + i \Omega \succeq 0$. This automatically enforces $\gamma^\intercal = \gamma$ and
$\gamma \succ 0$. -/
def IsCovarianceMatrix [Fintype m] [DecidableEq m]
    (γ : Matrix (m × Fin 2) (m × Fin 2) ℝ) : Prop :=
  (γ.map Complex.ofReal + Complex.I • (symplecticForm m).map Complex.ofReal).PosSemidef

/-- A quantum covariance matrix $\gamma$ represents a pure Gaussian state if and only if
$(\Omega \gamma)^2 = -I$ (equivalently, all symplectic eigenvalues equal $1$). -/
def IsPureCovarianceMatrix [Fintype m] [DecidableEq m]
    (γ : Matrix (m × Fin 2) (m × Fin 2) ℝ) : Prop :=
  IsCovarianceMatrix γ ∧ (symplecticForm m * γ) ^ 2 = -1

/-- The reduced covariance matrix $\gamma_A$ on Alice's modes $m_A$. -/
def marginalA (γ : Matrix ((mA ⊕ mB) × Fin 2) ((mA ⊕ mB) × Fin 2) ℝ) :
    Matrix (mA × Fin 2) (mA × Fin 2) ℝ :=
  fun i j => γ (Sum.inl i.1, i.2) (Sum.inl j.1, j.2)

/-- The single-mode bosonic thermal entropy function (in nats),
$$g(\nu) = \frac{\nu + 1}{2} \ln\frac{\nu + 1}{2} - \frac{\nu - 1}{2} \ln\frac{\nu - 1}{2},$$
with $0 \ln 0 = 0$ so that $g(1) = 0$. -/
noncomputable def bosonicEntropy (ν : ℝ) : ℝ :=
  ((ν + 1) / 2) * Real.log ((ν + 1) / 2) - ((ν - 1) / 2) * Real.log ((ν - 1) / 2)

/-- A Williamson normal form of a covariance matrix $\gamma$: a symplectic matrix $S$ and
symplectic eigenvalues $\nu_k \ge 1$ such that $\gamma = S \operatorname{diag}(\nu_k, \nu_k)
S^\intercal$. -/
def IsWilliamsonForm [Fintype m] [DecidableEq m]
    (γ S : Matrix (m × Fin 2) (m × Fin 2) ℝ) (ν : m → ℝ) : Prop :=
  IsSymplectic S ∧ (∀ k, 1 ≤ ν k) ∧
    γ = S * Matrix.diagonal (fun p : m × Fin 2 => ν p.1) * Sᵀ

/-- The Gaussian von Neumann entropy $S_{\mathrm{Gauss}}(\gamma) = \sum_k g(\nu_k)$ of a
covariance matrix $\gamma$. By Williamson's theorem, every valid covariance matrix admits a
Williamson normal form and its multiset of symplectic eigenvalues $\nu$ is uniquely determined by
$\gamma$, so the infimum over Williamson forms recovers the unique value. -/
noncomputable def gaussianEntropy [Fintype m] [DecidableEq m]
    (γ : Matrix (m × Fin 2) (m × Fin 2) ℝ) : ℝ≥0∞ :=
  ⨅ (S : Matrix (m × Fin 2) (m × Fin 2) ℝ) (ν : m → ℝ) (_ : IsWilliamsonForm γ S ν),
    ENNReal.ofReal (∑ k : m, bosonicEntropy (ν k))

/-- The covariance-matrix optimization for the Gaussian entanglement of formation [WGKWC04,
Proposition 1]:
$$E_G^{\mathrm{CM}}(\gamma) := \inf\bigl\{ S_{\mathrm{Gauss}}(\gamma_{p,A}) :
\gamma_p \text{ pure Gaussian},\; \gamma - \gamma_p \succeq 0 \bigr\}.$$ -/
noncomputable def covGaussianEntanglementOfFormation
    [Fintype mA] [DecidableEq mA] [Fintype mB] [DecidableEq mB]
    (γ : Matrix ((mA ⊕ mB) × Fin 2) ((mA ⊕ mB) × Fin 2) ℝ) : ℝ≥0∞ :=
  ⨅ (γp : Matrix ((mA ⊕ mB) × Fin 2) ((mA ⊕ mB) × Fin 2) ℝ)
    (_ : IsPureCovarianceMatrix γp) (_ : (γ - γp).PosSemidef),
    gaussianEntropy (marginalA γp)

/-- The canonical symplectic form is skew-symmetric: $\Omega^\intercal = -\Omega$. -/
@[category API, AMS 15]
theorem symplecticForm_transpose [DecidableEq m] :
    (symplecticForm m)ᵀ = -symplecticForm m := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases i <;> fin_cases j <;> by_cases h : a = b <;>
    simp [symplecticForm, h, eq_comm]

/-- The canonical symplectic form satisfies $\Omega^2 = -I$. -/
@[category API, AMS 15]
theorem symplecticForm_mul_self [Fintype m] [DecidableEq m] :
    symplecticForm m * symplecticForm m = -1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;> by_cases h : a = b <;>
    simp [symplecticForm, h]

/-- The identity matrix is symplectic. -/
@[category API, AMS 15]
theorem isSymplectic_one [Fintype m] [DecidableEq m] :
    IsSymplectic (1 : Matrix (m × Fin 2) (m × Fin 2) ℝ) := by
  simp [IsSymplectic]

/-- The vacuum covariance matrix $\gamma = I$ satisfies the uncertainty relation
$I + i \Omega \succeq 0$. -/
@[category test, AMS 15 81]
theorem isCovarianceMatrix_one [Fintype m] [DecidableEq m] :
    IsCovarianceMatrix (1 : Matrix (m × Fin 2) (m × Fin 2) ℝ) := by
  rw [IsCovarianceMatrix, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases i <;> fin_cases j <;> by_cases h : a = b <;>
      simp [Matrix.conjTranspose_apply, symplecticForm, h, eq_comm]
  · intro x
    have hval :
        star x ⬝ᵥ
          ((1 : Matrix (m × Fin 2) (m × Fin 2) ℝ).map Complex.ofReal +
            Complex.I • (symplecticForm m).map Complex.ofReal).mulVec x =
        ∑ a : m,
          ((Complex.normSq (x (a, 0) + Complex.I * x (a, 1)) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h0 :
          (∑ b : m,
            ((((1 : Matrix (m × Fin 2) (m × Fin 2) ℝ) (a, 0) (b, 0) : ℂ) +
              Complex.I * (symplecticForm m (a, 0) (b, 0) : ℂ)) * x (b, 0) +
            (((1 : Matrix (m × Fin 2) (m × Fin 2) ℝ) (a, 0) (b, 1) : ℂ) +
              Complex.I * (symplecticForm m (a, 0) (b, 1) : ℂ)) * x (b, 1))) =
          x (a, 0) + Complex.I * x (a, 1) := by
        rw [Finset.sum_eq_single a]
        · simp [symplecticForm]
        · intro b _ hba
          simp [symplecticForm, hba.symm]
        · intro h
          exact absurd (Finset.mem_univ a) h
      have h1 :
          (∑ b : m,
            ((((1 : Matrix (m × Fin 2) (m × Fin 2) ℝ) (a, 1) (b, 0) : ℂ) +
              Complex.I * (symplecticForm m (a, 1) (b, 0) : ℂ)) * x (b, 0) +
            (((1 : Matrix (m × Fin 2) (m × Fin 2) ℝ) (a, 1) (b, 1) : ℂ) +
              Complex.I * (symplecticForm m (a, 1) (b, 1) : ℂ)) * x (b, 1))) =
          -Complex.I * x (a, 0) + x (a, 1) := by
        rw [Finset.sum_eq_single a]
        · simp [symplecticForm]
        · intro b _ hba
          simp [symplecticForm, hba.symm]
        · intro h
          exact absurd (Finset.mem_univ a) h
      rw [h0, h1, Complex.normSq_eq_conj_mul_self]
      simp only [map_add, map_mul, Complex.conj_I, Complex.star_def]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hval]
    refine Finset.sum_nonneg fun a _ => ?_
    exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)

/-- The vacuum covariance matrix $\gamma = I$ is a pure Gaussian covariance matrix. -/
@[category test, AMS 15 81]
theorem isPureCovarianceMatrix_one [Fintype m] [DecidableEq m] :
    IsPureCovarianceMatrix (1 : Matrix (m × Fin 2) (m × Fin 2) ℝ) := by
  refine ⟨isCovarianceMatrix_one, ?_⟩
  rw [mul_one, sq, symplecticForm_mul_self]

/-- The single-mode bosonic entropy vanishes at the vacuum symplectic eigenvalue $\nu = 1$. -/
@[category test, AMS 81 94]
theorem bosonicEntropy_one : bosonicEntropy 1 = 0 := by
  norm_num [bosonicEntropy]

/-- The vacuum covariance matrix $\gamma = I$ has zero Gaussian entropy. -/
@[category test, AMS 15 81 94]
theorem gaussianEntropy_one [Fintype m] [DecidableEq m] :
    gaussianEntropy (1 : Matrix (m × Fin 2) (m × Fin 2) ℝ) = 0 := by
  refine le_antisymm ?_ bot_le
  refine iInf_le_of_le 1 (iInf_le_of_le (fun _ => 1) (iInf_le_of_le ?_ ?_))
  · refine ⟨isSymplectic_one, fun _ => le_rfl, ?_⟩
    simp
  · simp [bosonicEntropy_one]

/-- The covariance-matrix Gaussian entanglement of formation of the bipartite vacuum state
$\gamma = I$ is $0$. -/
@[category test, AMS 15 81 94]
theorem covGaussianEntanglementOfFormation_one
    [Fintype mA] [DecidableEq mA] [Fintype mB] [DecidableEq mB] :
    covGaussianEntanglementOfFormation
      (1 : Matrix ((mA ⊕ mB) × Fin 2) ((mA ⊕ mB) × Fin 2) ℝ) = 0 := by
  refine le_antisymm ?_ bot_le
  refine iInf_le_of_le 1 (iInf_le_of_le isPureCovarianceMatrix_one (iInf_le_of_le ?_ ?_))
  · rw [sub_self]
    exact Matrix.PosSemidef.zero
  · have hm : marginalA (1 : Matrix ((mA ⊕ mB) × Fin 2) ((mA ⊕ mB) × Fin 2) ℝ) = 1 := by
      ext i j
      simp [marginalA, Matrix.one_apply, Prod.ext_iff]
    rw [hm, gaussianEntropy_one]

end Symplectic

section BosonicFockSpace

variable {m mA mB : Type*}

/-- The bosonic Fock space $\mathcal{H}_m = \ell^2(m \to \mathbb{N}, \mathbb{C})$ for a finite
set of modes $m$, indexed by occupation-number configurations $\mathbf{n} : m \to \mathbb{N}$. -/
noncomputable abbrev FockSpace (m : Type*) := lp (fun _ : m → ℕ => ℂ) 2

/-- The Fock number-basis vector $|\mathbf{n}\rangle \in \mathcal{H}_m$. -/
noncomputable def fockBasis (m : Type*) [Fintype m] (n : m → ℕ) : FockSpace m :=
  lp.single 2 n 1

/-- The vacuum state $|0\rangle \in \mathcal{H}_m$. -/
noncomputable def vacuumState (m : Type*) [Fintype m] : FockSpace m :=
  fockBasis m 0

/-- The rank-one operator $|\psi\rangle\langle\psi|$ on $\mathcal{H}_m$. -/
noncomputable def pureState (ψ : FockSpace m) : FockSpace m →L[ℂ] FockSpace m :=
  ContinuousLinearMap.smulRight (innerSL ℂ ψ) ψ

/-- A bounded linear operator $\rho$ on $\mathcal{H}_m$ is a density operator if it is
self-adjoint, positive semidefinite, and trace-class with trace $1$. For a positive operator,
trace-class with trace $1$ is equivalent to $\sum_{\mathbf{n}} \langle \mathbf{n} | \rho |
\mathbf{n} \rangle = 1$. -/
def IsDensityOperator [Fintype m] (ρ : FockSpace m →L[ℂ] FockSpace m) : Prop :=
  ContinuousLinearMap.adjoint ρ = ρ ∧
    (∀ φ : FockSpace m, 0 ≤ (inner ℂ φ (ρ φ)).re) ∧
    Summable (fun n : m → ℕ => (inner ℂ (fockBasis m n) (ρ (fockBasis m n))).re) ∧
    (∑' n : m → ℕ, (inner ℂ (fockBasis m n) (ρ (fockBasis m n))).re) = 1

/-- The Fock-basis matrix element $\langle j | e^{i(\xi_Q Q + \xi_P P)} | k \rangle$ of the
single-mode Weyl displacement operator $D(\alpha) = e^{\alpha a^\dagger - \bar{\alpha} a}$ with
$\alpha = (-\xi_P + i \xi_Q) / \sqrt{2}$, given by the Cahill–Glauber formula. -/
noncomputable def singleModeWeylEntry (ξQ ξP : ℝ) (j k : ℕ) : ℂ :=
  let α : ℂ := ⟨-ξP / Real.sqrt 2, ξQ / Real.sqrt 2⟩
  Complex.exp (-((Complex.normSq α : ℝ) / 2 : ℂ)) *
    ((Real.sqrt ((j.factorial * k.factorial : ℕ) : ℝ) : ℝ) : ℂ) *
    ∑ r ∈ Finset.range (min j k + 1),
      α ^ (j - r) * (-starRingEnd ℂ α) ^ (k - r) /
        ((r.factorial * (j - r).factorial * (k - r).factorial : ℕ) : ℂ)

/-- The Fock-basis matrix element $\langle \mathbf{j} | W(\xi) | \mathbf{k} \rangle$ of the
$m$-mode Weyl operator $W(\xi) = \exp(i \xi^\intercal R)$. -/
noncomputable def weylEntry [Fintype m] (ξ : m × Fin 2 → ℝ) (j k : m → ℕ) : ℂ :=
  ∏ a : m, singleModeWeylEntry (ξ (a, 0)) (ξ (a, 1)) (j a) (k a)

/-- The Weyl characteristic function $\chi_\rho(\xi) = \operatorname{Tr}(\rho W(\xi))$ of a
state $\rho$ on $\mathcal{H}_m$, computed as the iterated Fock-basis trace
$\sum_{\mathbf{k}} \sum_{\mathbf{j}} \langle \mathbf{k} | \rho | \mathbf{j} \rangle
\langle \mathbf{j} | W(\xi) | \mathbf{k} \rangle$. -/
noncomputable def characteristicFunction [Fintype m]
    (ρ : FockSpace m →L[ℂ] FockSpace m) (ξ : m × Fin 2 → ℝ) : ℂ :=
  ∑' k : m → ℕ, ∑' j : m → ℕ,
    inner ℂ (fockBasis m k) (ρ (fockBasis m j)) * weylEntry ξ j k

/-- The Gaussian characteristic function $\exp(-\frac{1}{4}\xi^\intercal \gamma \xi + i d^\intercal
\xi)$ associated with covariance matrix $\gamma$ and displacement vector $d$. -/
noncomputable def gaussianCharFn [Fintype m]
    (γ : Matrix (m × Fin 2) (m × Fin 2) ℝ) (d : m × Fin 2 → ℝ) (ξ : m × Fin 2 → ℝ) : ℂ :=
  Complex.exp
    (((-(1 / 4 : ℝ) * dotProduct ξ (γ.mulVec ξ) : ℝ) : ℂ) +
      Complex.I * ((dotProduct d ξ : ℝ) : ℂ))

/-- A state $\rho$ on $\mathcal{H}_m$ is a Gaussian state with covariance matrix $\gamma$ and
displacement $d$ if it is a density operator, $\gamma$ is a valid quantum covariance matrix, and
$\chi_\rho(\xi) = \exp(-\frac{1}{4}\xi^\intercal \gamma \xi + i d^\intercal \xi)$ for all
$\xi \in \mathbb{R}^{2|m|}$. -/
def IsGaussianStateWith [Fintype m] [DecidableEq m]
    (ρ : FockSpace m →L[ℂ] FockSpace m)
    (γ : Matrix (m × Fin 2) (m × Fin 2) ℝ) (d : m × Fin 2 → ℝ) : Prop :=
  IsDensityOperator ρ ∧ IsCovarianceMatrix γ ∧
    ∀ ξ : m × Fin 2 → ℝ, characteristicFunction ρ ξ = gaussianCharFn γ d ξ

/-- A state $\rho$ on $\mathcal{H}_m$ is a Gaussian state if it is Gaussian for some valid
covariance matrix $\gamma$ and displacement vector $d$. -/
def IsGaussianState [Fintype m] [DecidableEq m] (ρ : FockSpace m →L[ℂ] FockSpace m) : Prop :=
  ∃ γ d, IsGaussianStateWith ρ γ d

/-- For a pure bipartite state $\psi \in \mathcal{H}_{m_A \oplus m_B}$ and a vector
$u \in \mathcal{H}_{m_A}$, the expectation value $\langle u | \operatorname{Tr}_B(|\psi\rangle
\langle\psi|) | u \rangle = \sum_{\mathbf{b}} |\sum_{\mathbf{a}} \overline{u(\mathbf{a})}
\psi(\mathbf{a}, \mathbf{b})|^2$. -/
noncomputable def reducedExpectation (ψ : FockSpace (mA ⊕ mB)) (u : FockSpace mA) : ℝ :=
  ∑' b : mB → ℕ, ‖∑' a : mA → ℕ, starRingEnd ℂ (u a) * ψ (Sum.elim a b)‖ ^ 2

/-- The entropy of entanglement $S(\operatorname{Tr}_B |\psi\rangle\langle\psi|)$ of a pure
bipartite state $\psi \in \mathcal{H}_{m_A \oplus m_B}$, expressed via the Schur–Peierls
variational characterization of von Neumann entropy as the infimum over all Hilbert bases of
$\mathcal{H}_{m_A}$ of the Shannon entropy of the diagonal probabilities. -/
noncomputable def pureEntanglementEntropy (ψ : FockSpace (mA ⊕ mB)) : ℝ≥0∞ :=
  ⨅ e : HilbertBasis (mA → ℕ) ℂ (FockSpace mA),
    ∑' k : mA → ℕ, ENNReal.ofReal (Real.negMulLog (reducedExpectation ψ (e k)))

/-- A Borel measure on a topological space. -/
abbrev BorelMeasure (α : Type*) [TopologicalSpace α] := @Measure α (borel α)

/-- A Borel probability measure $\mu$ on $\mathcal{H}_{m_A \oplus m_B}$ is a pure-state
decomposition of $\rho$ if $\mu$ is supported on unit vectors and has barycenter $\rho$, i.e.,
$\langle u | \rho | v \rangle = \int \langle u | \psi \rangle \langle \psi | v \rangle\, d\mu(\psi)$
for all $u, v \in \mathcal{H}_{m_A \oplus m_B}$. -/
def IsPureStateDecomposition
    (ρ : FockSpace (mA ⊕ mB) →L[ℂ] FockSpace (mA ⊕ mB))
    (μ : BorelMeasure (FockSpace (mA ⊕ mB))) : Prop :=
  letI : MeasurableSpace (FockSpace (mA ⊕ mB)) := borel _
  IsProbabilityMeasure μ ∧
    (∀ᵐ ψ ∂μ, ‖ψ‖ = 1) ∧
    ∀ u v : FockSpace (mA ⊕ mB),
      inner ℂ u (ρ v) = ∫ ψ, inner ℂ u ψ * inner ℂ ψ v ∂μ

/-- A pure-state decomposition of $\rho$ whose support consists almost surely of pure Gaussian
states. -/
def IsGaussianPureStateDecomposition [Fintype mA] [DecidableEq mA] [Fintype mB] [DecidableEq mB]
    (ρ : FockSpace (mA ⊕ mB) →L[ℂ] FockSpace (mA ⊕ mB))
    (μ : BorelMeasure (FockSpace (mA ⊕ mB))) : Prop :=
  letI : MeasurableSpace (FockSpace (mA ⊕ mB)) := borel _
  IsPureStateDecomposition ρ μ ∧ ∀ᵐ ψ ∂μ, IsGaussianState (pureState ψ)

/-- The entanglement of formation $E_F(\rho)$ of a bipartite state $\rho$ on
$\mathcal{H}_{m_A \oplus m_B}$, defined as the infimum of the average pure-state entanglement
entropy over all Borel probability-measure decompositions into pure states [Uh98, Sh08]. -/
noncomputable def entanglementOfFormation
    (ρ : FockSpace (mA ⊕ mB) →L[ℂ] FockSpace (mA ⊕ mB)) : ℝ≥0∞ :=
  letI : MeasurableSpace (FockSpace (mA ⊕ mB)) := borel _
  ⨅ (μ : BorelMeasure (FockSpace (mA ⊕ mB))) (_ : IsPureStateDecomposition ρ μ),
    ∫⁻ ψ, pureEntanglementEntropy ψ ∂μ

/-- The Gaussian entanglement of formation $E_G(\rho)$ of a bipartite state $\rho$ on
$\mathcal{H}_{m_A \oplus m_B}$, obtained by restricting the pure-state decomposition infimum to
pure Gaussian states [WGKWC04]. -/
noncomputable def gaussianEntanglementOfFormation
    [Fintype mA] [DecidableEq mA] [Fintype mB] [DecidableEq mB]
    (ρ : FockSpace (mA ⊕ mB) →L[ℂ] FockSpace (mA ⊕ mB)) : ℝ≥0∞ :=
  letI : MeasurableSpace (FockSpace (mA ⊕ mB)) := borel _
  ⨅ (μ : BorelMeasure (FockSpace (mA ⊕ mB))) (_ : IsGaussianPureStateDecomposition ρ μ),
    ∫⁻ ψ, pureEntanglementEntropy ψ ∂μ

/-- Inner product of a Fock basis vector with any vector in Fock space extracts its coordinate. -/
@[category API, AMS 47 81]
theorem inner_fockBasis_left [Fintype m] (n : m → ℕ) (φ : FockSpace m) :
    inner ℂ (fockBasis m n) φ = φ n := by
  simp [fockBasis, lp.inner_single_left]

/-- Inner product of any vector in Fock space with a Fock basis vector extracts the conjugated
coordinate. -/
@[category API, AMS 47 81]
theorem inner_fockBasis_right [Fintype m] (φ : FockSpace m) (n : m → ℕ) :
    inner ℂ φ (fockBasis m n) = starRingEnd ℂ (φ n) := by
  rw [← inner_conj_symm, inner_fockBasis_left]

/-- Every pure state $|\psi\rangle\langle\psi|$ of a unit vector $\psi$ is a density operator. -/
@[category API, AMS 47 81]
theorem isDensityOperator_pureState [Fintype m] {ψ : FockSpace m} (hψ : ‖ψ‖ = 1) :
    IsDensityOperator (pureState ψ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [pureState, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  · intro φ
    simp only [pureState, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_right, ← inner_conj_symm φ ψ]
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  · have hterm :
        (fun n : m → ℕ => (inner ℂ (fockBasis m n) (pureState ψ (fockBasis m n))).re) =
        (fun n : m → ℕ => ‖ψ n‖ ^ 2) := by
      funext n
      simp only [pureState, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        inner_smul_right, inner_fockBasis_right, inner_fockBasis_left]
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hterm]
    have hs := (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa using hs
  · have hterm :
        (fun n : m → ℕ => (inner ℂ (fockBasis m n) (pureState ψ (fockBasis m n))).re) =
        (fun n : m → ℕ => ‖ψ n‖ ^ 2) := by
      funext n
      simp only [pureState, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        inner_smul_right, inner_fockBasis_right, inner_fockBasis_left]
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hterm]
    have hnorm : ‖ψ‖ ^ 2 = ∑' n : m → ℕ, ‖ψ n‖ ^ 2 := by
      have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ψ
      simpa using h2
    rw [← hnorm, hψ, one_pow]

/-- The vacuum state $|0\rangle\langle 0|$ is a density operator. -/
@[category test, AMS 47 81]
theorem isDensityOperator_vacuum [Fintype m] : IsDensityOperator (pureState (vacuumState m)) := by
  apply isDensityOperator_pureState
  simp [vacuumState, fockBasis, lp.norm_single]

/-- The vacuum state $|0\rangle\langle 0|$ is a Gaussian state with covariance matrix $I$ and
zero displacement. -/
@[category test, AMS 47 81]
theorem isGaussianStateWith_vacuum [Fintype m] [DecidableEq m] :
    IsGaussianStateWith (pureState (vacuumState m)) 1 0 := by
  refine ⟨isDensityOperator_vacuum, isCovarianceMatrix_one, ?_⟩
  intro ξ
  rw [characteristicFunction]
  have hinner (k j : m → ℕ) :
      inner ℂ (fockBasis m k) (pureState (vacuumState m) (fockBasis m j)) =
        if k = 0 ∧ j = 0 then 1 else 0 := by
    simp only [pureState, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_right, inner_fockBasis_right, inner_fockBasis_left]
    simp only [vacuumState, fockBasis, lp.single_apply]
    by_cases hk : k = 0 <;> by_cases hj : j = 0 <;> simp [hk, hj]
  simp only [hinner]
  rw [tsum_eq_single (0 : m → ℕ)]
  · rw [tsum_eq_single (0 : m → ℕ)]
    · simp only [and_self, ↓reduceIte, one_mul, weylEntry, Pi.zero_apply, singleModeWeylEntry,
        min_self, zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero, Nat.factorial_zero,
        mul_one, pow_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, div_one]
      rw [← Complex.exp_sum, gaussianCharFn]
      congr 1
      simp only [Matrix.one_mulVec, dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        Complex.ofReal_zero, mul_zero, add_zero, Fintype.sum_prod_type, Fin.sum_univ_two,
        Complex.normSq_mk]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num)
      rw [div_mul_div_comm, div_mul_div_comm, hsq]
      ring
    · intro j hj
      simp [hj]
  · intro k hk
    simp [hk]

/-- The vacuum state $|0\rangle \in \mathcal{H}_{m_A \oplus m_B}$ is a product state and has zero
entanglement entropy. -/
@[category test, AMS 47 81 94]
theorem pureEntanglementEntropy_vacuum [Fintype mA] [Fintype mB] :
    pureEntanglementEntropy (vacuumState (mA ⊕ mB)) = 0 := by
  refine le_antisymm ?_ bot_le
  let e : HilbertBasis (mA → ℕ) ℂ (FockSpace mA) :=
    ⟨LinearIsometryEquiv.refl ℂ (FockSpace mA)⟩
  refine iInf_le_of_le e ?_
  have hzero (k : mA → ℕ) :
      ENNReal.ofReal (Real.negMulLog (reducedExpectation (vacuumState (mA ⊕ mB)) (e k))) = 0 := by
    have hek : e k = fockBasis mA k := by
      rw [← e.repr_symm_single k]
      rfl
    rw [hek, reducedExpectation]
    have hsum :
        (∑' b : mB → ℕ,
          ‖∑' a : mA → ℕ,
            starRingEnd ℂ (fockBasis mA k a) * vacuumState (mA ⊕ mB) (Sum.elim a b)‖ ^ 2) =
        if k = 0 then 1 else 0 := by
      rw [tsum_eq_single (0 : mB → ℕ)]
      · rw [tsum_eq_single k]
        · have h0 : Sum.elim k (0 : mB → ℕ) = 0 ↔ k = 0 := by
            constructor
            · intro h
              funext a
              have := congrFun h (Sum.inl a)
              simpa using this
            · rintro rfl
              funext x
              cases x <;> rfl
          by_cases hk : k = 0
          · simp [fockBasis, vacuumState, lp.single_apply, hk]
          · have hne : (0 : mA ⊕ mB → ℕ) ≠ Sum.elim k 0 := fun h => hk (h0.mp h.symm)
            simp [fockBasis, vacuumState, lp.single_apply, hk, hne]
        · intro a ha
          simp [fockBasis, lp.single_apply, Ne.symm ha]
      · intro b hb
        have hinner :
            (fun a : mA → ℕ =>
              starRingEnd ℂ (fockBasis mA k a) * vacuumState (mA ⊕ mB) (Sum.elim a b)) =
            fun _ => 0 := by
          funext a
          have hne : (0 : mA ⊕ mB → ℕ) ≠ Sum.elim a b := by
            intro h
            apply hb
            funext x
            have := congrFun h (Sum.inr x)
            simpa using this.symm
          simp [vacuumState, fockBasis, lp.single_apply, hne]
        rw [hinner, tsum_zero, norm_zero, zero_pow two_ne_zero]
    rw [hsum]
    by_cases hk : k = 0 <;> simp [hk, Real.negMulLog]
  simp [hzero]

/-- The entanglement of formation is always bounded above by the Gaussian entanglement of
formation: $E_F(\rho) \le E_G(\rho)$. -/
@[category API, AMS 47 81 94]
theorem entanglementOfFormation_le_gaussian
    [Fintype mA] [DecidableEq mA] [Fintype mB] [DecidableEq mB]
    (ρ : FockSpace (mA ⊕ mB) →L[ℂ] FockSpace (mA ⊕ mB)) :
    entanglementOfFormation ρ ≤ gaussianEntanglementOfFormation ρ := by
  refine le_iInf fun μ => le_iInf fun hμ => ?_
  exact iInf_le_of_le μ (iInf_le_of_le hμ.1 le_rfl)

/-- The Dirac measure at a unit vector $\psi$ is a pure-state decomposition of
$|\psi\rangle\langle\psi|$. -/
@[category API, AMS 47 81 94]
theorem isPureStateDecomposition_dirac {ψ : FockSpace (mA ⊕ mB)} (hψ : ‖ψ‖ = 1) :
    letI : MeasurableSpace (FockSpace (mA ⊕ mB)) := borel _
    IsPureStateDecomposition (pureState ψ) (Measure.dirac ψ) := by
  let _ : MeasurableSpace (FockSpace (mA ⊕ mB)) := borel _
  have : BorelSpace (FockSpace (mA ⊕ mB)) := ⟨rfl⟩
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [ae_dirac_iff (by measurability)]
    exact hψ
  · intro u v
    rw [integral_dirac' _ _ (Continuous.stronglyMeasurable (by fun_prop))]
    simp only [pureState, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_right]
    ring

/-- The Gaussian entanglement of formation of the bipartite vacuum state is $0$. -/
@[category test, AMS 47 81 94]
theorem gaussianEntanglementOfFormation_vacuum
    [Fintype mA] [DecidableEq mA] [Fintype mB] [DecidableEq mB] :
    gaussianEntanglementOfFormation (pureState (vacuumState (mA ⊕ mB))) = 0 := by
  let _ : MeasurableSpace (FockSpace (mA ⊕ mB)) := borel _
  have : BorelSpace (FockSpace (mA ⊕ mB)) := ⟨rfl⟩
  refine le_antisymm ?_ bot_le
  have hnorm : ‖vacuumState (mA ⊕ mB)‖ = 1 := by
    simp [vacuumState, fockBasis, lp.norm_single]
  have hdecomp :
      IsGaussianPureStateDecomposition (pureState (vacuumState (mA ⊕ mB)))
        (Measure.dirac (vacuumState (mA ⊕ mB))) := by
    refine ⟨isPureStateDecomposition_dirac hnorm, ?_⟩
    filter_upwards [ae_dirac_iff (measurableSet_singleton (vacuumState (mA ⊕ mB))) |>.mpr rfl]
      with φ hφ
    rw [Set.mem_singleton_iff.mp hφ]
    exact ⟨1, 0, isGaussianStateWith_vacuum⟩
  refine iInf_le_of_le (Measure.dirac (vacuumState (mA ⊕ mB))) (iInf_le_of_le hdecomp ?_)
  have hae : pureEntanglementEntropy =ᵐ[Measure.dirac (vacuumState (mA ⊕ mB))]
      fun _ => (0 : ℝ≥0∞) := by
    filter_upwards [ae_dirac_iff (measurableSet_singleton (vacuumState (mA ⊕ mB))) |>.mpr rfl]
      with φ hφ
    rw [Set.mem_singleton_iff.mp hφ, pureEntanglementEntropy_vacuum]
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- The entanglement of formation of the bipartite vacuum state is $0$. -/
@[category test, AMS 47 81 94]
theorem entanglementOfFormation_vacuum
    [Fintype mA] [DecidableEq mA] [Fintype mB] [DecidableEq mB] :
    entanglementOfFormation (pureState (vacuumState (mA ⊕ mB))) = 0 :=
  le_antisymm
    ((entanglementOfFormation_le_gaussian _).trans_eq gaussianEntanglementOfFormation_vacuum)
    bot_le

end BosonicFockSpace

section TwoModeStandardForm

/-- The phase-space permutation exchanging the two modes of a $(1 + 1)$-mode system. -/
def swapTwoMode : (Fin 1 ⊕ Fin 1) × Fin 2 → (Fin 1 ⊕ Fin 1) × Fin 2 :=
  Prod.map Sum.swap id

/-- A two-mode covariance matrix is symmetric if it is invariant under interchanging the two
modes $A$ and $B$. -/
def IsSymmetricTwoMode
    (γ : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ) : Prop :=
  ∀ i j, γ (swapTwoMode i) (swapTwoMode j) = γ i j

/-- The standard-form covariance matrix of a symmetric two-mode Gaussian state [GWKWC03]:
$$\gamma(n, k_x, k_p) = \begin{pmatrix}
n & 0 & k_x & 0 \\
0 & n & 0 & -k_p \\
k_x & 0 & n & 0 \\
0 & -k_p & 0 & n
\end{pmatrix}.$$ -/
def symmetricStandardCov (n kx kp : ℝ) :
    Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ :=
  fun i j =>
    if i.2 ≠ j.2 then 0
    else if i.1 = j.1 then n
    else if i.2 = 0 then kx else -kp

/-- Every standard-form matrix $\gamma(n, k_x, k_p)$ is symmetric under interchanging the two
modes. -/
@[category test, AMS 15 81]
theorem isSymmetricTwoMode_symmetricStandardCov (n kx kp : ℝ) :
    IsSymmetricTwoMode (symmetricStandardCov n kx kp) := by
  intro ⟨a, p⟩ ⟨b, q⟩
  cases a <;> cases b <;> fin_cases p <;> fin_cases q <;>
    simp [swapTwoMode, symmetricStandardCov]

end TwoModeStandardForm

/--
**Open Quantum Problem 29 (Entanglement of formation for Gaussian states).**
Does the entanglement of formation $E_F(\rho)$ equal the Gaussian entanglement of formation
$E_G(\rho)$ for every bipartite bosonic Gaussian state $\rho$ on $n_A + n_B$ modes?

See [KW05, Problem 29] and [WGKWC04].
-/
@[category research open, question, AMS 47 81 94]
theorem entanglement_of_formation_gaussian :
    ∀ (nA nB : ℕ)
      (ρ : FockSpace (Fin nA ⊕ Fin nB) →L[ℂ] FockSpace (Fin nA ⊕ Fin nB)),
      IsGaussianState ρ →
        entanglementOfFormation ρ = gaussianEntanglementOfFormation ρ := by
  sorry

/--
Wolf, Giedke, Krüger, Werner and Cirac [WGKWC04, Proposition 1]: for every bipartite Gaussian
state $\rho$ with covariance matrix $\gamma$ and displacement $d$, the Gaussian entanglement of
formation equals the covariance-matrix optimization
$$E_G(\rho) = \inf\bigl\{ S_{\mathrm{Gauss}}(\gamma_{p,A}) : \gamma_p \text{ pure Gaussian},\;
\gamma - \gamma_p \succeq 0 \bigr\},$$
which is achieved by Gaussian-weighted phase-space translates of a single pure Gaussian state.
-/
@[category research solved, AMS 15 47 81 94]
theorem entanglement_of_formation_gaussian.variants.cov_optimization
    (nA nB : ℕ)
    (ρ : FockSpace (Fin nA ⊕ Fin nB) →L[ℂ] FockSpace (Fin nA ⊕ Fin nB))
    (γ : Matrix ((Fin nA ⊕ Fin nB) × Fin 2) ((Fin nA ⊕ Fin nB) × Fin 2) ℝ)
    (d : (Fin nA ⊕ Fin nB) × Fin 2 → ℝ)
    (hρ : IsGaussianStateWith ρ γ d) :
    gaussianEntanglementOfFormation ρ = covGaussianEntanglementOfFormation γ := by
  sorry

/--
Giedke, Wolf, Krüger, Werner and Cirac [GWKWC03, Proposition 2]: for every symmetric two-mode
Gaussian state $\rho$, the entanglement of formation equals the Gaussian entanglement of formation.
-/
@[category research solved, AMS 15 47 81 94]
theorem entanglement_of_formation_gaussian.variants.symmetric_two_mode
    (ρ : FockSpace (Fin 1 ⊕ Fin 1) →L[ℂ] FockSpace (Fin 1 ⊕ Fin 1))
    (γ : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ)
    (d : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ)
    (hρ : IsGaussianStateWith ρ γ d) (hsym : IsSymmetricTwoMode γ) :
    entanglementOfFormation ρ = gaussianEntanglementOfFormation ρ := by
  sorry

/--
Giedke, Wolf, Krüger, Werner and Cirac [GWKWC03, Proposition 2]: explicit formula for the
entanglement of formation of a symmetric two-mode Gaussian state in standard form
$\gamma(n, k_x, k_p)$ with $k_x \ge k_p \ge 0$. Setting
$\delta := \min\bigl(1, \sqrt{(n - k_x)(n - k_p)}\bigr)$, one has
$$E_F(\rho) = g\left(\frac{\delta + \delta^{-1}}{2}\right),$$
where $g(\nu) = \frac{\nu+1}{2}\ln\frac{\nu+1}{2} - \frac{\nu-1}{2}\ln\frac{\nu-1}{2}$.
-/
@[category research solved, AMS 15 47 81 94]
theorem entanglement_of_formation_gaussian.variants.symmetric_two_mode_formula
    (ρ : FockSpace (Fin 1 ⊕ Fin 1) →L[ℂ] FockSpace (Fin 1 ⊕ Fin 1))
    (n kx kp : ℝ) (d : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ)
    (hkp : 0 ≤ kp) (hk : kp ≤ kx)
    (hρ : IsGaussianStateWith ρ (symmetricStandardCov n kx kp) d) :
    let δ : ℝ := min 1 (Real.sqrt ((n - kx) * (n - kp)))
    entanglementOfFormation ρ = ENNReal.ofReal (bosonicEntropy ((δ + δ⁻¹) / 2)) := by
  sorry

end OpenQuantumProblem29
