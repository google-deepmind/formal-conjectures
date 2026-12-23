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
# Pólya's conjecture for Neumann eigenvalues

Let $\Omega \subset \mathbb{R}^d$ be a bounded domain and let
$0 = \mu_0(\Omega) \le \mu_1(\Omega) \le \cdots$ be the Neumann eigenvalues of the Laplacian,
counted with multiplicity. Pólya conjectured that
$$\mu_k(\Omega) \le 4\pi^2 \left(\frac{k}{\omega_d |\Omega|}\right)^{2/d}$$
for every $k \ge 0$, where $\omega_d$ is the volume of the unit ball. Equivalently, the Neumann
counting function is at least as large as the leading term in Weyl's law.

Pólya proved the inequality for tiling domains. The conjecture is known for Euclidean balls: the
disk was treated by Filonov, Levitin, Polterovich and Sher, and higher-dimensional balls were
treated independently by the same authors and by Li. The inequality for a general bounded domain
remains open.

Mathlib has no Sobolev spaces, so the eigenvalues are defined by the Rayleigh--Ritz min-max
principle on smooth functions on $\mathbb{R}^d$. For a bounded Lipschitz domain this agrees with
the usual $H^1$ definition.

*References:*
- [Pól61] G. Pólya, *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. **11**
  (1961), 419–433.
- [FLPS23] N. Filonov, M. Levitin, I. Polterovich and D. A. Sher, *Pólya's conjecture for
  Euclidean balls*, Invent. Math. **234** (2023), 129–169.
- [FLPS26] N. Filonov, M. Levitin, I. Polterovich and D. A. Sher, *Pólya's conjecture for
  higher-dimensional Neumann balls*, arXiv:2607.29305, 2026.
- [Li26] Y. Li, *Pólya's conjecture for the Neumann eigenvalues on Euclidean balls*,
  arXiv:2607.25958, 2026.

*AMS classification:* 35P15.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff EuclideanGeometry RealInnerProductSpace

namespace PolyaNeumannEigenvalueConjecture

variable {d : ℕ}

/-- The Rayleigh quotient $\int_\Omega |\nabla u|^2 / \int_\Omega u^2$. -/
noncomputable def rayleighQuotient (Ω : Set (ℝ^d)) (u : ℝ^d → ℝ) : ℝ :=
  (∫ x in Ω, ‖gradient u x‖ ^ 2) / ∫ x in Ω, u x ^ 2

/-- A finite-dimensional space of smooth functions on which $u \mapsto \int_\Omega u^2$ is
positive definite after restriction to $\Omega$. -/
def IsNeumannTestSpace (Ω : Set (ℝ^d)) (W : Submodule ℝ (ℝ^d → ℝ)) : Prop :=
  (∀ u ∈ W, ContDiff ℝ ∞ u) ∧
    ∀ u ∈ W, u =ᵐ[volume.restrict Ω] 0 → u = 0

/-- The $k$-th Neumann eigenvalue, with $\mu_0(\Omega) = 0$, by the min-max principle. -/
noncomputable def neumannEigenvalue (k : ℕ) (Ω : Set (ℝ^d)) : ℝ :=
  sInf {lam : ℝ | ∃ W : Submodule ℝ (ℝ^d → ℝ),
    Module.finrank ℝ W = k + 1 ∧ IsNeumannTestSpace Ω W ∧
      ∀ u ∈ W, u ≠ 0 → rayleighQuotient Ω u ≤ lam}

/-- The volume of the unit ball in $\mathbb{R}^d$. -/
noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  (volume (Metric.closedBall (0 : ℝ^d) 1)).toReal

/-- Pólya's upper bound for the $k$-th Neumann eigenvalue. -/
noncomputable def polyaNeumannBound (d k : ℕ) (Ω : Set (ℝ^d)) : ℝ :=
  4 * Real.pi ^ 2 * ((k : ℝ) / (unitBallVolume d * (volume Ω).toReal)) ^ ((2 : ℝ) / d)

/-- The Rayleigh quotient is nonnegative. -/
@[category test, AMS 35]
theorem rayleighQuotient_nonneg (Ω : Set (ℝ^d)) (u : ℝ^d → ℝ) :
    0 ≤ rayleighQuotient Ω u :=
  div_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)

/-- A bounded set in $\mathbb{R}^d$ has finite volume. -/
@[category API, AMS 35]
lemma volume_lt_top_of_isBounded {Ω : Set (ℝ^d)} (hΩb : Bornology.IsBounded Ω) :
    volume Ω < ⊤ := by
  obtain ⟨r, hr⟩ := hΩb.subset_ball (0 : ℝ^d)
  exact (measure_mono hr).trans_lt measure_ball_lt_top

/-- A nonzero constant function has Rayleigh quotient zero on a nonempty bounded open set. -/
@[category test, AMS 35]
theorem rayleighQuotient_const {Ω : Set (ℝ^d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩn : Ω.Nonempty) {c : ℝ} (_hc : c ≠ 0) :
    rayleighQuotient Ω (fun _ => c) = 0 := by
  have hvol : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos (hΩo.measure_pos volume hΩn).ne' (volume_lt_top_of_isBounded hΩb).ne
  have hden : ∫ _ in Ω, c ^ 2 = (volume Ω).toReal * c ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
  have hnum : ∫ x in Ω, ‖gradient (fun _ : ℝ^d => c) x‖ ^ 2 = 0 := by
    simp [gradient_fun_const]
  rw [rayleighQuotient, hnum, hden]
  exact zero_div _

/-- The constant functions form a one-dimensional Neumann test space. -/
@[category API, AMS 35]
lemma isNeumannTestSpace_span_one {Ω : Set (ℝ^d)} (hΩo : IsOpen Ω) (hΩn : Ω.Nonempty) :
    IsNeumannTestSpace Ω (Submodule.span ℝ {(fun _ : ℝ^d => (1 : ℝ))}) := by
  constructor
  · intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have : (c • fun _ : ℝ^d => (1 : ℝ)) = fun _ => c := by
      ext x
      simp
    rw [this]
    exact contDiff_const
  · intro u hu hae
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hfun : (c • fun _ : ℝ^d => (1 : ℝ)) = fun _ => c := by
      ext x
      simp
    rw [hfun] at hae ⊢
    by_cases hc : c = 0
    · ext x
      simp [hc]
    · have hvol : volume Ω ≠ 0 := (hΩo.measure_pos volume hΩn).ne'
      have hmem : ∀ᵐ x ∂volume.restrict Ω, c = 0 := by
        filter_upwards [hae] with x hx
        simpa using hx
      have hset : {x : ℝ^d | ¬ c = 0} = Set.univ := by
        ext x
        simp [hc]
      have hnull : (volume.restrict Ω) Set.univ = 0 := by
        rw [← hset]
        exact ae_iff.mp hmem
      have : volume Ω = 0 := by
        simpa [Measure.restrict_apply] using hnull
      exact (hvol this).elim

/-- Every Neumann eigenvalue is nonnegative. -/
@[category test, AMS 35]
theorem neumannEigenvalue_nonneg (k : ℕ) (Ω : Set (ℝ^d)) :
    0 ≤ neumannEigenvalue k Ω := by
  refine Real.sInf_nonneg ?_
  rintro lam ⟨W, hdim, hW, hbound⟩
  have hWne : W ≠ ⊥ := by
    intro hbot
    have hzero : Module.finrank ℝ W = 0 := by rw [hbot, finrank_bot]
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  exact (rayleighQuotient_nonneg Ω u).trans (hbound u hu hu0)

/-- The first Neumann eigenvalue of a nonempty bounded open set is zero. -/
@[category test, AMS 35]
theorem neumannEigenvalue_zero {Ω : Set (ℝ^d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩn : Ω.Nonempty) :
    neumannEigenvalue 0 Ω = 0 := by
  refine le_antisymm ?_ (neumannEigenvalue_nonneg 0 Ω)
  let W : Submodule ℝ (ℝ^d → ℝ) := Submodule.span ℝ {(fun _ : ℝ^d => (1 : ℝ))}
  have hfin : Module.finrank ℝ W = 1 :=
    finrank_span_singleton (by
      intro h
      have := congrFun h (0 : ℝ^d)
      simp at this)
  have hmem : (0 : ℝ) ∈ {lam : ℝ | ∃ W : Submodule ℝ (ℝ^d → ℝ),
      Module.finrank ℝ W = 0 + 1 ∧ IsNeumannTestSpace Ω W ∧
        ∀ u ∈ W, u ≠ 0 → rayleighQuotient Ω u ≤ lam} := by
    refine ⟨W, by simp [hfin], isNeumannTestSpace_span_one hΩo hΩn, ?_⟩
    intro u hu hu0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hc : c ≠ 0 := by
      intro hc
      apply hu0
      simp [hc]
    have : (c • fun _ : ℝ^d => (1 : ℝ)) = fun _ => c := by
      ext x
      simp
    rw [this, rayleighQuotient_const hΩo hΩb hΩn hc]
  refine csInf_le ?_ hmem
  refine ⟨0, ?_⟩
  rintro lam ⟨W, hdim, hW, hbound⟩
  have hWne : W ≠ ⊥ := by
    intro hbot
    have hzero : Module.finrank ℝ W = 0 := by rw [hbot, finrank_bot]
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  exact (rayleighQuotient_nonneg Ω u).trans (hbound u hu hu0)

/-- Pólya's bound is positive for $k \ge 1$ on a set of positive finite volume. -/
@[category test, AMS 35]
theorem polyaNeumannBound_pos {k : ℕ} (hk : 1 ≤ k) {Ω : Set (ℝ^d)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩn : Ω.Nonempty) :
    0 < polyaNeumannBound d k Ω := by
  have hvol : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos (hΩo.measure_pos volume hΩn).ne' (volume_lt_top_of_isBounded hΩb).ne
  have hball : 0 < unitBallVolume d := by
    have hpos : 0 < volume (Metric.closedBall (0 : ℝ^d) 1) :=
      (Metric.isOpen_ball.measure_pos volume ⟨0, by simp⟩).trans_le
        (measure_mono Metric.ball_subset_closedBall)
    have hfin : volume (Metric.closedBall (0 : ℝ^d) 1) < ⊤ :=
      measure_closedBall_lt_top
    exact ENNReal.toReal_pos hpos.ne' hfin.ne
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hbase : 0 < (k : ℝ) / (unitBallVolume d * (volume Ω).toReal) :=
    div_pos hkpos (mul_pos hball hvol)
  have hpow : 0 < ((k : ℝ) / (unitBallVolume d * (volume Ω).toReal)) ^ ((2 : ℝ) / d) :=
    Real.rpow_pos_of_pos hbase _
  have hpi : 0 < (4 : ℝ) * Real.pi ^ 2 := by positivity
  exact mul_pos hpi hpow

/--
Pólya's conjecture for Neumann eigenvalues. For every $d \ge 1$, every nonempty bounded open set
$\Omega \subset \mathbb{R}^d$, and every $k \ge 0$,
$\mu_k(\Omega) \le 4\pi^2 (k / (\omega_d |\Omega|))^{2/d}$.
-/
@[category research open, AMS 35]
theorem polya_neumann_eigenvalue_conjecture :
    ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (ℝ^d), IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
      ∀ k : ℕ, neumannEigenvalue k Ω ≤ polyaNeumannBound d k Ω := by
  sorry

end PolyaNeumannEigenvalueConjecture
