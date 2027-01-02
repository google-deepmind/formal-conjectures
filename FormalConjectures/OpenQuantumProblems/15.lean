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
# Open Quantum Problem 15: Separability from spectrum

**Problem:** For which spectra $\lambda$ is every state $\rho$ on $\mathbb{C}^N \otimes \mathbb{C}^M$
with spectrum $\lambda$ separable?

A state $\rho$ is *absolutely separable*, or *separable from spectrum*, if $U \rho U^\dagger$ is
separable for every unitary $U$ [KZ01]. This depends only on the spectrum of $\rho$, so the problem
asks for a characterization of the absolutely separable spectra.

A separable state has a positive partial transpose (PPT). A state $\rho$ is *absolutely PPT* if
$U \rho U^\dagger$ is PPT for every unitary $U$. Hildebrand [Hi07] characterized the absolutely PPT
spectra by linear matrix inequalities. The problem page names the open question whether absolute
separability is equivalent to absolute PPT [AJR15]. We state this question as
`separability_from_spectrum`. The converse implication holds: see
`IsAbsolutelySeparable.isAbsolutelyPPT`.

Known cases:
- Johnston [Jo13, Theorem 1] answered the question positively on $\mathbb{C}^2 \otimes
  \mathbb{C}^M$. There a state with eigenvalues $\lambda_1 \ge \dots \ge \lambda_{2M} \ge 0$ is
  absolutely separable if and only if
  $\lambda_1 \le \lambda_{2M-1} + 2\sqrt{\lambda_{2M-2}\lambda_{2M}}$. For $M = 2$ this is the
  two-qubit criterion of Verstraete, Audenaert, De Bie and De Moor [VADD01, Theorem 1].
- Gurvits and Barnum [GB02, Corollary 3] showed that every state on
  $\mathbb{C}^N \otimes \mathbb{C}^M$ with purity $\operatorname{tr} \rho^2 \le 1/(NM - 1)$ is
  separable. The purity is unitarily invariant, so such a state is absolutely separable. We
  state this as `separability_from_spectrum.variants.purity`.

*References:*
- Open Quantum Problems, Problem 15:
  <https://oqp.iqoqi.oeaw.ac.at/separability-from-spectrum>
- Formal Conjectures issue #3421:
  <https://github.com/google-deepmind/formal-conjectures/issues/3421>
- [KZ01] M. Kuś and K. Życzkowski, *Geometry of entangled states*,
  Phys. Rev. A 63, 032307 (2001), [arXiv:quant-ph/0006068](https://arxiv.org/abs/quant-ph/0006068).
- [VADD01] F. Verstraete, K. Audenaert, T. De Bie and B. De Moor,
  *Maximally entangled mixed states of two qubits*, Phys. Rev. A 64, 012316 (2001),
  [arXiv:quant-ph/0011110](https://arxiv.org/abs/quant-ph/0011110).
- [GB02] L. Gurvits and H. Barnum,
  *Largest separable balls around the maximally mixed bipartite quantum state*,
  Phys. Rev. A 66, 062311 (2002), [arXiv:quant-ph/0204159](https://arxiv.org/abs/quant-ph/0204159).
- [Hi07] R. Hildebrand, *Positive partial transpose from spectra*, Phys. Rev. A 76, 052325 (2007),
  [arXiv:quant-ph/0502170](https://arxiv.org/abs/quant-ph/0502170).
- [Jo13] N. Johnston, *Separability from spectrum for qubit-qudit states*,
  Phys. Rev. A 88, 062330 (2013), [arXiv:1309.2006](https://arxiv.org/abs/1309.2006).
- [AJR15] S. Arunachalam, N. Johnston and V. Russo,
  *Is absolute separability determined by the partial transpose?*,
  Quantum Inf. Comput. 15, 0694–0720 (2015), [arXiv:1405.5853](https://arxiv.org/abs/1405.5853).
- [KBH+26] T. V. Kondra, P. Barrios Hita, J. Neumann, H. Kampermann and D. Bruß,
  *Fundamental limitations on entanglement extraction from purity*,
  [arXiv:2605.29197](https://arxiv.org/abs/2605.29197) (2026).
- [Koc26] R. Kocupyr,
  *Matrix-Level Results on Open Quantum Problem 15 (Separability from Spectrum)
  Certified in Lean 4*, [hexagon:2612.02322v2](https://hexagonmath.org/2612.02322v2) (2026);
  code archived at [10.5281/zenodo.25416336](https://doi.org/10.5281/zenodo.25416336).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem15

open Matrix (IsDensityMatrix)

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The partial transpose $\rho^\Gamma$ on the second factor, defined by
$(X \otimes Y)^\Gamma = X \otimes Y^\intercal$ on simple tensors and extended linearly. -/
def partialTranspose (ρ : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => ρ (i.1, j.2) (j.1, i.2)

/-- A state has a positive partial transpose (is PPT) if $\rho^\Gamma \succeq 0$. -/
def IsPPT (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef

/-- A state on $\mathbb{C}^n \otimes \mathbb{C}^m$ is separable if it is a convex combination
$\sum_i p_i\, \alpha_i \otimes \beta_i$ of products of density matrices. By Carathéodory's theorem,
finite sums suffice. -/
def IsSeparable (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (α : Fin r → Matrix n n ℂ) (β : Fin r → Matrix m m ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityMatrix (α i)) ∧
      (∀ i, IsDensityMatrix (β i)) ∧ ρ = ∑ i, p i • (α i ⊗ₖ β i)

variable [DecidableEq n] [DecidableEq m]

/-- A state $\rho$ is absolutely separable (separable from spectrum) if $U \rho U^\dagger$ is
separable for every unitary $U$. -/
def IsAbsolutelySeparable (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsSeparable (U * ρ * star U)

/-- A state $\rho$ is absolutely PPT (PPT from spectrum) if $U \rho U^\dagger$ is PPT for every
unitary $U$. -/
def IsAbsolutelyPPT (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsPPT (U * ρ * star U)

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
/-- The partial transpose of $X \otimes Y$ is $X \otimes Y^\intercal$. -/
@[category test, AMS 15 81]
theorem partialTranspose_kronecker (X : Matrix n n ℂ) (Y : Matrix m m ℂ) :
    partialTranspose (X ⊗ₖ Y) = X ⊗ₖ Yᵀ := by
  ext i j
  simp [partialTranspose]

omit [DecidableEq n] [DecidableEq m] in
/-- A product of density matrices is separable. -/
@[category test, AMS 15 81]
theorem isSeparable_kronecker {α : Matrix n n ℂ} {β : Matrix m m ℂ} (hα : IsDensityMatrix α)
    (hβ : IsDensityMatrix β) : IsSeparable (α ⊗ₖ β) :=
  ⟨1, fun _ => 1, fun _ => α, fun _ => β, fun _ => zero_le_one, by simp, fun _ => hα,
    fun _ => hβ, by simp⟩

omit [DecidableEq n] [DecidableEq m] in
/-- A separable state is PPT. -/
@[category API, AMS 15 81]
theorem IsSeparable.isPPT {ρ : Matrix (n × m) (n × m) ℂ} (h : IsSeparable ρ) : IsPPT ρ := by
  obtain ⟨r, p, α, β, hp, -, hα, hβ, rfl⟩ := h
  have : partialTranspose (∑ i, p i • (α i ⊗ₖ β i)) = ∑ i, p i • (α i ⊗ₖ (β i)ᵀ) := by
    ext x y
    simp [partialTranspose, Matrix.sum_apply]
  rw [IsPPT, this]
  exact Matrix.posSemidef_sum _ fun i _ => ((hα i).1.kronecker (hβ i).1.transpose).smul (hp i)

/-- An absolutely separable state is absolutely PPT. -/
@[category API, AMS 15 81]
theorem IsAbsolutelySeparable.isAbsolutelyPPT {ρ : Matrix (n × m) (n × m) ℂ}
    (h : IsAbsolutelySeparable ρ) : IsAbsolutelyPPT ρ :=
  fun U hU => (h U hU).isPPT

/-- The projector onto a coordinate basis vector is a density matrix. -/
@[category API, AMS 15 81]
theorem isDensityMatrix_single_diag_one {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι) :
    IsDensityMatrix (Matrix.single u u (1 : ℂ)) :=
  Matrix.isDensityMatrix_single_diag_one u

/-- A diagonal density matrix in a product basis is separable. -/
@[category API, AMS 15 81]
theorem IsDensityMatrix.isSeparable_diagonal {f : n × m → ℂ}
    (hρ : IsDensityMatrix (Matrix.diagonal f)) : IsSeparable (Matrix.diagonal f) := by
  have hf : ∀ i, 0 ≤ f i := Matrix.posSemidef_diagonal_iff.mp hρ.1
  have hcast (i : n × m) : ((f i).re : ℂ) = f i :=
    Complex.ext rfl ((Complex.nonneg_iff.mp (hf i)).2)
  let e := (Fintype.equivFin (n × m)).symm
  refine ⟨Fintype.card (n × m), fun j => (f (e j)).re,
    fun j => Matrix.single (e j).1 (e j).1 1, fun j => Matrix.single (e j).2 (e j).2 1,
    fun j => (Complex.nonneg_iff.mp (hf (e j))).1, ?_, fun j => isDensityMatrix_single_diag_one (e j).1,
    fun j => isDensityMatrix_single_diag_one (e j).2, ?_⟩
  · rw [e.sum_comp (fun i => (f i).re)]
    simpa [Matrix.trace, Complex.re_sum] using congrArg Complex.re hρ.2
  · have hs (i : n × m) : (f i).re • (1 : ℂ) = f i := by
      simpa only [Complex.real_smul, mul_one] using hcast i
    simp only [Matrix.single_kronecker_single, one_mul, Matrix.smul_single, hs]
    change Matrix.diagonal f = ∑ i, Matrix.single (e i) (e i) (f (e i))
    rw [e.sum_comp (fun j => Matrix.single j j (f j))]
    exact (Matrix.sum_single_eq_diagonal f).symm

/-- A scalar density matrix is absolutely separable. -/
@[category textbook, AMS 15 81]
theorem IsDensityMatrix.isAbsolutelySeparable_smul_one {c : ℝ}
    (hρ : IsDensityMatrix (c • (1 : Matrix (n × m) (n × m) ℂ))) :
    IsAbsolutelySeparable (c • (1 : Matrix (n × m) (n × m) ℂ)) := by
  intro U hU
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.mem_unitaryGroup_iff.mp hU]
  have he : c • (1 : Matrix (n × m) (n × m) ℂ) =
      Matrix.diagonal (fun _ : n × m => (c : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [Complex.real_smul, h]
  rw [he] at hρ ⊢
  exact OpenQuantumProblem15.IsDensityMatrix.isSeparable_diagonal hρ

/--
**Open Quantum Problem 15, absolute PPT versus absolute separability.** Is every absolutely PPT
state on $\mathbb{C}^N \otimes \mathbb{C}^M$ absolutely separable?

A positive answer would reduce the characterization of absolutely separable spectra to Hildebrand's
characterization of absolutely PPT spectra [Hi07]. See [AJR15].
-/
@[category research open, question, AMS 15 81]
theorem separability_from_spectrum :
    ∀ (N M : ℕ) (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ), IsDensityMatrix ρ →
      IsAbsolutelyPPT ρ → IsAbsolutelySeparable ρ := by
  sorry

/--
Gurvits and Barnum [GB02, Corollary 3]: a state on $\mathbb{C}^N \otimes \mathbb{C}^M$ with purity
$\operatorname{tr} \rho^2 \le 1/(NM - 1)$ is separable. The purity is unitarily invariant, so such a
state is absolutely separable.
-/
@[category research solved, AMS 15 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000017&version=1"]
theorem separability_from_spectrum.variants.purity (N M : ℕ)
    (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) (hρ : IsDensityMatrix ρ)
    (h : (ρ * ρ).trace.re ≤ 1 / ((N : ℝ) * M - 1)) : IsAbsolutelySeparable ρ := by
  sorry

/--
Positive resolution of **Open Quantum Problem 15** on $\mathbb{C}^2 \otimes \mathbb{C}^2$
([VADD01, Theorem 1]; [Jo13, Theorem 1] for $M = 2$): every two-qubit density matrix that is
absolutely PPT is absolutely separable.
-/
@[category research solved, AMS 15 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000036"]
theorem separability_from_spectrum.variants.two_qubit
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hρ : IsDensityMatrix ρ)
    (h : IsAbsolutelyPPT ρ) : IsAbsolutelySeparable ρ := by
  sorry

/--
Verstraete, Audenaert, De Bie and De Moor [VADD01, Theorem 1]: a two-qubit density matrix $\rho$
with ordered spectrum $\mu_1 \ge \mu_2 \ge \mu_3 \ge \mu_4 \ge 0$ ($\sum_i \mu_i = 1$) is
absolutely separable if and only if $\mu_1 \le \mu_3 + 2\sqrt{\mu_2 \mu_4}$.
-/
@[category research solved, AMS 15 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000036"]
theorem separability_from_spectrum.variants.verstraete_audenaert_de_moor
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ₁ μ₂ μ₃ μ₄ : ℝ)
    (h4 : 0 ≤ μ₄) (h34 : μ₄ ≤ μ₃) (h23 : μ₃ ≤ μ₂) (h12 : μ₂ ≤ μ₁)
    (htr : μ₁ + μ₂ + μ₃ + μ₄ = 1)
    (hspec : ∃ V ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ,
      ρ = V * Matrix.diagonal (fun p : Fin 2 × Fin 2 =>
        ((if p = (0, 0) then μ₁ else if p = (0, 1) then μ₂
          else if p = (1, 0) then μ₃ else μ₄ : ℝ) : ℂ)) * star V) :
    IsAbsolutelySeparable ρ ↔ μ₁ ≤ μ₃ + 2 * Real.sqrt (μ₂ * μ₄) := by
  sorry

/--
Strict improvement beyond the Gurvits–Barnum purity ball $1/(NM - 1)$ [GB02] under absolute PPT:
for all $N, M \ge 2$, there exists $\eta > 0$ such that every absolutely PPT state $\rho$ on
$\mathbb{C}^N \otimes \mathbb{C}^M$ with $\operatorname{tr} \rho^2 \le 1/(NM - 1) + \eta$ is
absolutely separable. See [Koc26].
-/
@[category research solved, AMS 15 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000121&version=1"]
theorem separability_from_spectrum.variants.purity_beyond_gurvits_barnum
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M) :
    ∃ η : ℝ, 0 < η ∧ ∀ (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ),
      IsDensityMatrix ρ → IsAbsolutelyPPT ρ →
      (ρ * ρ).trace.re ≤ 1 / ((N : ℝ) * M - 1) + η →
      IsAbsolutelySeparable ρ := by
  sorry

/--
Every absolutely PPT state on $\mathbb{C}^N \otimes \mathbb{C}^M$ ($N, M \ge 2$) whose partial
transpose is singular ($\det(\rho^\Gamma) = 0$) is separable. See [Koc26].
-/
@[category research solved, AMS 15 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000121&version=1"]
theorem separability_from_spectrum.variants.singular_pt_separable
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hρ : IsDensityMatrix ρ) (hAPPT : IsAbsolutelyPPT ρ)
    (hsing : (partialTranspose ρ).det = 0) :
    IsSeparable ρ := by
  sorry

/--
Uniform interior gap: for all $N, M \ge 2$, there exists $\varepsilon > 0$ such that every
entangled absolutely PPT state $\rho$ on $\mathbb{C}^N \otimes \mathbb{C}^M$ stays uniformly
bounded away from the boundaries of both the state cone ($\lambda_{\min}(\rho) \ge \varepsilon$)
and the PPT cone ($\lambda_{\min}(\rho^\Gamma) \ge \varepsilon$). This does not assert that
entangled absolutely PPT states exist. See [Koc26].
-/
@[category research solved, AMS 15 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000121&version=1"]
theorem separability_from_spectrum.variants.appt_entangled_interior_gap
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ),
      IsDensityMatrix ρ → IsAbsolutelyPPT ρ → ¬ IsSeparable ρ →
      (∀ v : Fin N × Fin M → ℂ, (star v ⬝ᵥ v) = 1 → ε ≤ (star v ⬝ᵥ ρ.mulVec v).re) ∧
      (∀ v : Fin N × Fin M → ℂ, (star v ⬝ᵥ v) = 1 →
        ε ≤ (star v ⬝ᵥ (partialTranspose ρ).mulVec v).re) := by
  sorry

/--
Strict extension of the Kondra et al. [KBH+26] spectral-ratio separability threshold
$(N + 1)/(N - 1)$ under ordinary PPT: for all $2 \le N \le M$, there exists $\eta' > 0$ such that
every invertible PPT state $\rho$ on $\mathbb{C}^N \otimes \mathbb{C}^M$ whose spectrum lies in
$[b, a]$ ($b > 0$) with $a / b \le (N + 1)/(N - 1) + \eta'$ is separable. See [Koc26].
-/
@[category research solved, AMS 15 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000121&version=1"]
theorem separability_from_spectrum.variants.spectral_ratio_beyond_kondra
    (N M : ℕ) (hN : 2 ≤ N) (hNM : N ≤ M) :
    ∃ η' : ℝ, 0 < η' ∧ ∀ (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ),
      IsDensityMatrix ρ → IsPPT ρ →
      (∃ a b : ℝ, 0 < b ∧ a / b ≤ ((N : ℝ) + 1) / ((N : ℝ) - 1) + η' ∧
        (∀ v : Fin N × Fin M → ℂ, (star v ⬝ᵥ v) = 1 →
          b ≤ (star v ⬝ᵥ ρ.mulVec v).re ∧ (star v ⬝ᵥ ρ.mulVec v).re ≤ a)) →
      IsSeparable ρ := by
  sorry

/--
Exact sharp absolute separability for every rank-2 two-level two-qutrit state: for every rank-2
orthogonal projector $P$ on $\mathbb{C}^3 \otimes \mathbb{C}^3$ and every $0 \le x \le \sqrt{2}$,
the state $(I + x P)/(9 + 2x)$ is absolutely separable. See [Koc26].
-/
@[category research solved, AMS 15 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000121&version=1"]
theorem separability_from_spectrum.variants.rank_two_two_level_as_3x3
    (P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hPh : P.IsHermitian) (hPi : P * P = P) (hPtr : P.trace = 2)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ Real.sqrt 2) :
    IsAbsolutelySeparable (((9 + 2 * x : ℝ) : ℂ)⁻¹ • (1 + (x : ℂ) • P)) := by
  sorry

/--
Exact sharpness above $\sqrt{2}$ for rank-2 two-level two-qutrit states: for every
$x > \sqrt{2}$, there exists a rank-2 orthogonal projector $P$ on $\mathbb{C}^3 \otimes
\mathbb{C}^3$ such that $(I + x P)/(9 + 2x)$ fails to be absolutely PPT. See [Koc26].
-/
@[category research solved, AMS 15 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000121&version=1"]
theorem separability_from_spectrum.variants.rank_two_two_level_not_appt_gt_sqrt2
    (x : ℝ) (hx : Real.sqrt 2 < x) :
    ∃ P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      P.IsHermitian ∧ P * P = P ∧ P.trace = 2 ∧
      ¬ IsAbsolutelyPPT (((9 + 2 * x : ℝ) : ℂ)⁻¹ • (1 + (x : ℂ) • P)) := by
  sorry

/--
Local invertible Sinkhorn marginal balancing does not preserve absolute PPT: on
$\mathbb{C}^3 \otimes \mathbb{C}^3$, there exist an absolutely separable (hence absolutely PPT)
density matrix $\rho$ and invertible local filters $A, B \in \mathrm{GL}_3(\mathbb{C})$ such that
the normalized filtered state $\sigma = ((A \otimes B) \rho (A \otimes B)^\dagger) /
\operatorname{tr}((A \otimes B) \rho (A \otimes B)^\dagger)$ has maximally mixed marginals
$\operatorname{tr}_B(\sigma) = \operatorname{tr}_A(\sigma) = \frac{1}{3} I_3$ and is separable,
yet fails to be absolutely PPT. See [Koc26].
-/
@[category research solved, AMS 15 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000121&version=1"]
theorem separability_from_spectrum.variants.sinkhorn_balanced_breaks_appt_3x3 :
    ∃ (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
      (A B : Matrix (Fin 3) (Fin 3) ℂ),
      IsDensityMatrix ρ ∧ IsAbsolutelySeparable ρ ∧ IsAbsolutelyPPT ρ ∧
      A.det ≠ 0 ∧ B.det ≠ 0 ∧
      let σ := (((A ⊗ₖ B) * ρ * star (A ⊗ₖ B)).trace)⁻¹ • ((A ⊗ₖ B) * ρ * star (A ⊗ₖ B))
      IsDensityMatrix σ ∧
      (∀ i j : Fin 3, (∑ k : Fin 3, σ (i, k) (j, k)) = if i = j then (1 / 3 : ℂ) else 0) ∧
      (∀ i j : Fin 3, (∑ k : Fin 3, σ (k, i) (k, j)) = if i = j then (1 / 3 : ℂ) else 0) ∧
      IsSeparable σ ∧ ¬ IsAbsolutelyPPT σ := by
  sorry

end OpenQuantumProblem15
