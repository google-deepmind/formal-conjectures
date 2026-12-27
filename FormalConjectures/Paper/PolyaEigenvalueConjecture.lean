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
# Pólya's conjecture on Dirichlet and Neumann Laplacian eigenvalues

Let $\Omega \subset \mathbb{R}^d$ ($d \ge 1$) be a bounded nonempty open set, let
$0 < \lambda_1(\Omega) \le \lambda_2(\Omega) \le \cdots$ be the eigenvalues of the Dirichlet
Laplacian $-\Delta$ on $\Omega$, and let
$0 = \mu_0(\Omega) \le \mu_1(\Omega) \le \cdots$ be the eigenvalues of the Neumann Laplacian
$-\Delta$ on $\Omega$, counted with multiplicity and characterized variationally via the
Courant–Fischer–Weyl min-max principle.

**Pólya's conjecture** [Po54, Po61; FLPS23, Remark 1.1, eq. (1.7)] asserts that for every
$k \ge 1$ (Dirichlet) and every $k \ge 0$ (Neumann),
$$\mu_k(\Omega) \le \frac{4\pi^2}{(\omega_d \cdot |\Omega|)^{2/d}} \, k^{2/d}
  \le \lambda_k(\Omega),$$
where $\omega_d = \operatorname{vol}(B_d(0, 1))$ is the volume of the $d$-dimensional unit ball
and $|\Omega|$ is the Lebesgue measure of $\Omega$.

Pólya [Po61] proved the Dirichlet conjecture for tiling domains, and proved the Neumann
conjecture for tiling domains under additional tiling assumptions that Kellner later removed
(see [FLPS23, Section 1]), and
Filonov–Levitin–Polterovich–Sher [FLPS23] proved the Dirichlet conjecture for all Euclidean balls
and the Neumann conjecture for the disk. The Neumann conjecture for higher-dimensional balls was
proved independently in [FLPS26] and [Li26]. Both inequalities remain open for general domains in
dimension $d \ge 2$.

The Neumann eigenvalues are defined via the shared Rayleigh–Ritz min-max construction
`Spectral.neumannEigenvalue` on smooth functions on $\mathbb{R}^d$. For a bounded domain with
Lipschitz boundary (captured by `Spectral.HasLipschitzBoundary`), restrictions of globally smooth
functions are dense in $H^1(\Omega)$, so this agrees with the usual $H^1$ Neumann spectrum. This
density can fail without boundary regularity, for example on a domain with an interior slit, so
the Neumann statement assumes a Lipschitz boundary.

*References:*
* [FLPS23] N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, *Pólya's conjecture for
  Euclidean balls*, Invent. Math. 234 (2023), 129–169, Remark 1.1, eq. (1.7),
  [doi:10.1007/s00222-023-01198-1](https://doi.org/10.1007/s00222-023-01198-1).
* [Po54] G. Pólya, *Mathematics and Plausible Reasoning*, Princeton University Press (1954).
* [Po61] G. Pólya, *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. (3) 11
  (1961), 419–433.
* [FLPS26] N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, *Pólya's conjecture for
  higher-dimensional Neumann balls*, arXiv:2607.29305, 2026.
* [Li26] Y. Li, *Pólya's conjecture for the Neumann eigenvalues on Euclidean balls*,
  arXiv:2607.25958, 2026.
-/

@[expose] public section

open MeasureTheory Spectral
open scoped ContDiff

namespace PolyaEigenvalueConjecture

/-- The Weyl leading-term threshold $\frac{4\pi^2}{(\omega_d \cdot |\Omega|)^{2/d}} k^{2/d}$
appearing in Pólya's conjecture [FLPS23, eq. (1.7)]. -/
noncomputable def polyaBound {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) : ℝ :=
  (4 * Real.pi ^ 2) /
      (((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
        (volume Ω).toReal) ^ ((2 : ℝ) / (d : ℝ))) *
    (k : ℝ) ^ ((2 : ℝ) / (d : ℝ))

/-- A bounded set in $\mathbb{R}^d$ has finite volume. -/
@[category API, AMS 35]
lemma volume_lt_top_of_isBounded {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩb : Bornology.IsBounded Ω) : volume Ω < ⊤ := by
  obtain ⟨r, hr⟩ := hΩb.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  exact (measure_mono hr).trans_lt measure_ball_lt_top

/-- A nonzero constant function has Rayleigh quotient zero on a nonempty bounded open set. -/
@[category test, AMS 35]
theorem rayleighQuotient_const {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (_hopen : IsOpen Ω) (_hbdd : Bornology.IsBounded Ω) (_hne : Ω.Nonempty) {c : ℝ}
    (_hc : c ≠ 0) : rayleighQuotient Ω (fun _ => c) = 0 := by
  have hden : ∫ _ in Ω, c ^ 2 = (volume Ω).toReal * c ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
  have hnum : ∫ x in Ω, ‖gradient (fun _ : EuclideanSpace ℝ (Fin d) => c) x‖ ^ 2 = 0 := by
    simp [gradient_fun_const]
  rw [rayleighQuotient, hnum, hden]
  exact zero_div _

/-- The constant functions form a one-dimensional Neumann test space. -/
@[category API, AMS 35]
lemma isNeumannTestSpace_span_one {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) :
    IsNeumannTestSpace Ω (Submodule.span ℝ {(fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ))}) := by
  constructor
  · intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have : (c • fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) = fun _ => c := by ext x; simp
    rw [this]
    exact contDiff_const
  · intro u hu hae
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hfun : (c • fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) = fun _ => c := by
      ext x; simp
    rw [hfun] at hae ⊢
    by_cases hc : c = 0
    · ext x; simp [hc]
    · have hvol : volume Ω ≠ 0 := (hopen.measure_pos volume hne).ne'
      have hmem : ∀ᵐ x ∂volume.restrict Ω, c = 0 := by
        filter_upwards [hae] with x hx; simpa using hx
      have hset : {x : EuclideanSpace ℝ (Fin d) | ¬ c = 0} = Set.univ := by ext x; simp [hc]
      have hnull : (volume.restrict Ω) Set.univ = 0 := by rw [← hset]; exact ae_iff.mp hmem
      have : volume Ω = 0 := by simpa [Measure.restrict_apply] using hnull
      exact (hvol this).elim

/-- The first Neumann eigenvalue $\mu_0(\Omega)$ of a nonempty bounded open set is zero. -/
@[category test, AMS 35]
theorem neumannEigenvalue_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    neumannEigenvalue Ω 0 = 0 := by
  refine le_antisymm ?_ (neumannEigenvalue_nonneg Ω 0)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
    Submodule.span ℝ {(fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ))}
  have hfin : Module.finrank ℝ W = 1 :=
    finrank_span_singleton (by
      intro h
      have := congrFun h (0 : EuclideanSpace ℝ (Fin d))
      simp at this)
  have hmem : (0 : ℝ) ∈ {lam : ℝ | ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ),
      Module.finrank ℝ W = 0 + 1 ∧ IsNeumannTestSpace Ω W ∧
        ∀ u ∈ W, u ≠ 0 → rayleighQuotient Ω u ≤ lam} := by
    refine ⟨W, by simp [hfin], isNeumannTestSpace_span_one hopen hne, ?_⟩
    intro u hu hu0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hc : c ≠ 0 := by intro hc; apply hu0; simp [hc]
    have : (c • fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) = fun _ => c := by ext x; simp
    rw [this, rayleighQuotient_const hopen hbdd hne hc]
  refine csInf_le ?_ hmem
  refine ⟨0, ?_⟩
  rintro lam ⟨W, hdim, _, hbound⟩
  have hWne : W ≠ ⊥ := by
    intro hbot
    have hzero : Module.finrank ℝ W = 0 := by rw [hbot, finrank_bot]
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  exact (rayleighQuotient_nonneg Ω u).trans (hbound u hu hu0)

/-- **Pólya's Conjecture — Dirichlet case** [Po54; FLPS23, Remark 1.1, eq. (1.7)].
For every dimension $d \ge 1$, every bounded nonempty open set $\Omega \subset \mathbb{R}^d$, and
every $k \ge 1$,
$$\lambda_k(\Omega) \ge \frac{4\pi^2}{(\omega_d \cdot |\Omega|)^{2/d}} \, k^{2/d}.$$ -/
@[category research open, AMS 35 58]
theorem polya_eigenvalue_conjecture {d : ℕ} (hd : 1 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (k : ℕ) (hk : 1 ≤ k) :
    polyaBound Ω k ≤ dirichletEigenvalue Ω k := by
  sorry

/-- **Pólya's Conjecture — Neumann case** [Po61; FLPS23, Remark 1.1, eq. (1.7)].
For every dimension $d \ge 1$, every bounded nonempty open set $\Omega \subset \mathbb{R}^d$ with
Lipschitz boundary, and every $k \ge 0$,
$$\mu_k(\Omega) \le \frac{4\pi^2}{(\omega_d \cdot |\Omega|)^{2/d}} \, k^{2/d}.$$ -/
@[category research open, AMS 35 58]
theorem polya_eigenvalue_conjecture.variants.neumann {d : ℕ} (hd : 1 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (hlip : HasLipschitzBoundary Ω) (k : ℕ) :
    neumannEigenvalue Ω k ≤ polyaBound Ω k := by
  sorry

end PolyaEigenvalueConjecture
