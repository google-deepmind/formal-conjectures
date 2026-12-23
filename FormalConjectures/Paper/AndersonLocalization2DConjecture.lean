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
# The two-dimensional Anderson localization conjecture

The Anderson model on $\mathbb{Z}^2$ is the random Schrödinger operator
$$(H_{\lambda,\omega}\psi)(x) = \sum_{|e|=1} \psi(x+e) + \lambda\,\omega(x)\,\psi(x),$$
where the values $\omega(x)$ are independent and uniformly distributed on $[-1,1]$. The kinetic
term is the adjacency operator of the square lattice. For every bounded potential the operator is
bounded and self-adjoint on $\ell^2(\mathbb{Z}^2)$.

Anderson localization asserts that disorder produces pure point spectrum. In one dimension this
holds at every nonzero disorder. In dimension at least three, extended states are expected at weak
disorder. In two dimensions the scaling theory of Abrahams, Anderson, Licciardello and Ramakrishnan
predicts localization at every nonzero disorder. Simon records the corresponding spectral statement
as Problem 2: for $\nu = 2$, the spectrum is dense pure point for every width of the potential
distribution.

Localization is known in one dimension, and in higher dimension at strong disorder or near spectral
edges. A September 2026 manuscript claims a proof of almost-sure pure point spectrum at every
positive disorder on $\mathbb{Z}^2$. That claim has not been independently verified, and the
statement below is recorded as open.

*References:*
- [An58] P. W. Anderson, *Absence of diffusion in certain random lattices*, Phys. Rev. 109 (1958),
  1492–1505.
- [AALR79] E. Abrahams, P. W. Anderson, D. C. Licciardello and T. V. Ramakrishnan, *Scaling theory
  of localization: absence of quantum diffusion in two dimensions*, Phys. Rev. Lett. 42 (1979),
  673–676.
- [Si00] B. Simon, *Schrödinger operators in the twenty-first century*, Mathematical Physics 2000,
  283–288. Problem 2.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace AndersonLocalization2D

/-- The Hilbert space $\ell^2(\mathbb{Z}^2,\mathbb{C})$. -/
noncomputable abbrev ℓ2Z2 := lp (fun _ : ℤ × ℤ => ℂ) 2

instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- Clamp a real number to the interval $[-1,1]$. -/
noncomputable def clampUnitReal (t : ℝ) : ℝ :=
  max (-1) (min 1 t)

/-- Clamp a potential to $[-1,1]$ at every lattice site. -/
noncomputable def clampUnit (ω : ℤ × ℤ → ℝ) : ℤ × ℤ → ℝ :=
  fun x => clampUnitReal (ω x)

@[category API, AMS 82]
lemma abs_clampUnitReal_le (t : ℝ) : |clampUnitReal t| ≤ 1 := by
  dsimp [clampUnitReal]
  rcases le_total t (-1) with ht | ht
  · have : min 1 t = t := min_eq_right (ht.trans (by norm_num))
    simp [this, max_eq_left ht]
  · rcases le_total t 1 with ht' | ht'
    · have hmin : min 1 t = t := min_eq_right ht'
      have hmax : max (-1) t = t := max_eq_right ht
      simp [hmin, hmax, abs_le.2 ⟨ht, ht'⟩]
    · have : min 1 t = 1 := min_eq_left ht'
      simp [this]

@[category API, AMS 82]
lemma abs_clampUnit_le (ω : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : |clampUnit ω x| ≤ 1 :=
  abs_clampUnitReal_le _

/-- Translation of a square-summable function, $(T_d\psi)(x) = \psi(x+d)$. -/
noncomputable def translateFun (d : ℤ × ℤ) (ψ : ℓ2Z2) : ℤ × ℤ → ℂ :=
  fun x => ψ (x + d)

@[category API, AMS 82]
lemma summable_norm_sq (ψ : ℓ2Z2) : Summable fun x : ℤ × ℤ => ‖ψ x‖ ^ (2 : ℝ) := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).1 (lp.memℓp ψ)
  simpa using h

@[category API, AMS 82]
lemma memℓp_translateFun (d : ℤ × ℤ) (ψ : ℓ2Z2) : Memℓp (translateFun d ψ) 2 := by
  have htr : Summable fun x : ℤ × ℤ => ‖ψ (x + d)‖ ^ (2 : ℝ) :=
    (Equiv.summable_iff (Equiv.addRight d)).2 (summable_norm_sq ψ)
  refine (memℓp_gen_iff (p := 2) (by norm_num)).2 ?_
  simpa [translateFun] using htr

/-- The unitary lattice shift $(T_d\psi)(x) = \psi(x+d)$. -/
noncomputable def translateOp (d : ℤ × ℤ) : ℓ2Z2 →L[ℂ] ℓ2Z2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟨translateFun d ψ, memℓp_translateFun d ψ⟩
      map_add' := fun _ _ => by
        ext x
        rfl
      map_smul' := fun _ _ => by
        ext x
        rfl }
    1 fun ψ => by
      let ψd : ℓ2Z2 := ⟨translateFun d ψ, memℓp_translateFun d ψ⟩
      have hnorm : ‖ψd‖ = ‖ψ‖ := by
        have hL := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψd
        have hR := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψ
        have hsum : ∑' x : ℤ × ℤ, ‖ψd x‖ ^ (2 : ℝ) = ∑' x : ℤ × ℤ, ‖ψ x‖ ^ (2 : ℝ) :=
          (Equiv.addRight d).tsum_eq fun x => ‖ψ x‖ ^ (2 : ℝ)
        have hpow : ‖ψd‖ ^ (2 : ℝ) = ‖ψ‖ ^ (2 : ℝ) := by
          simpa using hL.trans (hsum.trans hR.symm)
        exact Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) (norm_nonneg ψd) (norm_nonneg ψ) hpow
      change ‖ψd‖ ≤ 1 * ‖ψ‖
      simp [hnorm]

@[category API, AMS 82]
lemma translateOp_apply (d : ℤ × ℤ) (ψ : ℓ2Z2) (x : ℤ × ℤ) :
    translateOp d ψ x = ψ (x + d) :=
  rfl

/-- The adjacency operator of the square lattice. -/
noncomputable def adjacencyOp : ℓ2Z2 →L[ℂ] ℓ2Z2 :=
  translateOp (1, 0) + translateOp (-(1, 0)) + translateOp (0, 1) + translateOp (-(0, 1))

@[category API, AMS 82]
lemma adjacencyOp_apply (ψ : ℓ2Z2) (x : ℤ × ℤ) :
    adjacencyOp ψ x =
      ψ (x + (1, 0)) + ψ (x + (-1, 0)) + ψ (x + (0, 1)) + ψ (x + (0, -1)) :=
  rfl

/-- Multiplication by a bounded potential. -/
noncomputable def potentialFun (V : ℤ × ℤ → ℝ) (ψ : ℓ2Z2) : ℤ × ℤ → ℂ :=
  fun x => (V x : ℂ) * ψ x

@[category API, AMS 82]
lemma memℓp_potentialFun (V : ℤ × ℤ → ℝ) (hV : ∃ M, ∀ x, |V x| ≤ M) (ψ : ℓ2Z2) :
    Memℓp (potentialFun V ψ) 2 := by
  obtain ⟨M, hM⟩ := hV
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hψ := summable_norm_sq ψ
  have hbound : ∀ x, ‖potentialFun V ψ x‖ ^ (2 : ℝ) ≤ (max M 0) ^ 2 * ‖ψ x‖ ^ (2 : ℝ) := by
    intro x
    have hVx : |V x| ≤ max M 0 := (hM x).trans (le_max_left _ _)
    have : ‖potentialFun V ψ x‖ ≤ max M 0 * ‖ψ x‖ := by
      simp [potentialFun, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right hVx (norm_nonneg _)
    have hpow := Real.rpow_le_rpow (norm_nonneg _) this (by norm_num : (0 : ℝ) ≤ 2)
    have hrw : (max M 0 * ‖ψ x‖) ^ (2 : ℝ) = (max M 0) ^ 2 * ‖ψ x‖ ^ (2 : ℝ) := by
      rw [Real.mul_rpow hM0 (norm_nonneg _), Real.rpow_two, Real.rpow_two]
    exact hpow.trans_eq hrw
  have hsum : Summable fun x : ℤ × ℤ => ‖potentialFun V ψ x‖ ^ (2 : ℝ) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hbound (hψ.mul_left _)
  refine (memℓp_gen_iff (p := 2) (by norm_num)).2 ?_
  simpa using hsum

/-- The bounded multiplication operator associated with a bounded potential. -/
noncomputable def potentialOp (V : ℤ × ℤ → ℝ) (hV : ∃ M, ∀ x, |V x| ≤ M) :
    ℓ2Z2 →L[ℂ] ℓ2Z2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟨potentialFun V ψ, memℓp_potentialFun V hV ψ⟩
      map_add' := fun ψ φ => by
        ext x
        change potentialFun V (ψ + φ) x = potentialFun V ψ x + potentialFun V φ x
        simp [potentialFun, mul_add]
      map_smul' := fun c ψ => by
        ext x
        change potentialFun V (c • ψ) x = c * potentialFun V ψ x
        simp [potentialFun, mul_left_comm] }
    (max (Classical.choose hV) 0) fun ψ => by
      let M := max (Classical.choose hV) 0
      let ψV : ℓ2Z2 := ⟨potentialFun V ψ, memℓp_potentialFun V hV ψ⟩
      have hM : ∀ x, |V x| ≤ M := fun x =>
        (Classical.choose_spec hV x).trans (le_max_left _ _)
      have hM0 : 0 ≤ M := le_max_right _ _
      have hL := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψV
      have hR := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψ
      have hpoint : ∀ x, ‖ψV x‖ ^ (2 : ℝ) ≤ M ^ 2 * ‖ψ x‖ ^ (2 : ℝ) := by
        intro x
        have : ‖potentialFun V ψ x‖ ≤ M * ‖ψ x‖ := by
          simp [potentialFun, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
        have hpow := Real.rpow_le_rpow (norm_nonneg _) this (by norm_num : (0 : ℝ) ≤ 2)
        have hrw : (M * ‖ψ x‖) ^ (2 : ℝ) = M ^ 2 * ‖ψ x‖ ^ (2 : ℝ) := by
          rw [Real.mul_rpow hM0 (norm_nonneg _), Real.rpow_two, Real.rpow_two]
        exact hpow.trans_eq hrw
      have hsumL : Summable fun x => ‖ψV x‖ ^ (2 : ℝ) := summable_norm_sq ψV
      have hsumR : Summable fun x => ‖ψ x‖ ^ (2 : ℝ) := summable_norm_sq ψ
      have htsum : ∑' x, ‖ψV x‖ ^ (2 : ℝ) ≤ ∑' x, M ^ 2 * ‖ψ x‖ ^ (2 : ℝ) :=
        hsumL.tsum_le_tsum hpoint (hsumR.mul_left _)
      have hnorm : ‖ψV‖ ^ (2 : ℝ) ≤ (M * ‖ψ‖) ^ (2 : ℝ) := by
        have hL' : ‖ψV‖ ^ (2 : ℝ) = ∑' x, ‖ψV x‖ ^ (2 : ℝ) := by simpa using hL
        have hR' : ‖ψ‖ ^ (2 : ℝ) = ∑' x, ‖ψ x‖ ^ (2 : ℝ) := by simpa using hR
        rw [hL']
        have : ∑' x, M ^ (2 : ℝ) * ‖ψ x‖ ^ (2 : ℝ) = M ^ (2 : ℝ) * ‖ψ‖ ^ (2 : ℝ) := by
          rw [tsum_mul_left, ← hR']
        rw [Real.mul_rpow hM0 (norm_nonneg _)]
        exact htsum.trans_eq (by simpa [Real.rpow_two] using this)
      have := (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))
        (by norm_num : (0 : ℝ) < 2)).1 hnorm
      change ‖ψV‖ ≤ M * ‖ψ‖
      exact this

@[category API, AMS 82]
lemma potentialOp_apply (V : ℤ × ℤ → ℝ) (hV : ∃ M, ∀ x, |V x| ≤ M) (ψ : ℓ2Z2) (x : ℤ × ℤ) :
    potentialOp V hV ψ x = (V x : ℂ) * ψ x := by
  simp [potentialOp, potentialFun]

/-- The two-dimensional Anderson Hamiltonian. The potential is clamped to $[-1,1]$, so the
operator is bounded for every real configuration. -/
noncomputable def andersonHamiltonian (lam : ℝ) (ω : ℤ × ℤ → ℝ) : ℓ2Z2 →L[ℂ] ℓ2Z2 :=
  adjacencyOp + (lam : ℂ) • potentialOp (clampUnit ω) ⟨1, abs_clampUnit_le ω⟩

/-- A bounded operator has pure point spectrum when its eigenvectors span a dense subspace. -/
def HasPurePointSpectrum (T : ℓ2Z2 →L[ℂ] ℓ2Z2) : Prop :=
  (Submodule.span ℂ {ψ : ℓ2Z2 | ∃ E : ℝ, T ψ = (E : ℂ) • ψ}).topologicalClosure = ⊤

/-- The uniform probability measure on $[-1,1]$. -/
noncomputable def unifUnitMeasure : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)

/-- The product of independent uniform laws on $[-1,1]$, indexed by $\mathbb{Z}^2$. -/
noncomputable def unifProductMeasure : Measure (ℤ × ℤ → ℝ) :=
  Measure.infinitePi fun _ : ℤ × ℤ => unifUnitMeasure

@[category API, AMS 82]
lemma unifUnitMeasure_isProbabilityMeasure : IsProbabilityMeasure unifUnitMeasure := by
  constructor
  have hvol : volume (Set.Icc (-1 : ℝ) 1) = 2 := by
    rw [Real.volume_Icc]
    norm_num
  simp [unifUnitMeasure, hvol]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

instance : IsProbabilityMeasure unifUnitMeasure :=
  unifUnitMeasure_isProbabilityMeasure

@[category API, AMS 82]
lemma translateOp_norm_le (d : ℤ × ℤ) : ‖translateOp d‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

@[category API, AMS 82]
lemma adjacencyOp_norm_le : ‖adjacencyOp‖ ≤ 4 := by
  have h1 := translateOp_norm_le (1, 0)
  have h2 := translateOp_norm_le (-1, 0)
  have h3 := translateOp_norm_le (0, 1)
  have h4 := translateOp_norm_le (0, -1)
  calc
    ‖adjacencyOp‖ ≤ ‖translateOp (1, 0) + translateOp (-1, 0) + translateOp (0, 1)‖ +
        ‖translateOp (0, -1)‖ := norm_add_le _ _
    _ ≤ ‖translateOp (1, 0) + translateOp (-1, 0)‖ + ‖translateOp (0, 1)‖ +
        ‖translateOp (0, -1)‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ ‖translateOp (1, 0)‖ + ‖translateOp (-1, 0)‖ + ‖translateOp (0, 1)‖ +
        ‖translateOp (0, -1)‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ 4 := by linarith

@[category API, AMS 82]
lemma potentialOp_norm_le (V : ℤ × ℤ → ℝ) (hV : ∃ M, ∀ x, |V x| ≤ M)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |V x| ≤ M) :
    ‖potentialOp V hV‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 ?_
  intro ψ
  let ψV : ℓ2Z2 := potentialOp V hV ψ
  have hL := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψV
  have hR := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψ
  have hpoint : ∀ x, ‖ψV x‖ ^ (2 : ℝ) ≤ M ^ (2 : ℝ) * ‖ψ x‖ ^ (2 : ℝ) := by
    intro x
    have hx : ‖ψV x‖ ≤ M * ‖ψ x‖ := by
      simp [ψV, potentialOp_apply, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hx (by norm_num : (0 : ℝ) ≤ 2)
    have hrw : (M * ‖ψ x‖) ^ (2 : ℝ) = M ^ (2 : ℝ) * ‖ψ x‖ ^ (2 : ℝ) :=
      Real.mul_rpow hM0 (norm_nonneg _)
    exact hpow.trans_eq hrw
  have hsumL := summable_norm_sq ψV
  have hsumR := summable_norm_sq ψ
  have htsum : ∑' x, ‖ψV x‖ ^ (2 : ℝ) ≤ ∑' x, M ^ (2 : ℝ) * ‖ψ x‖ ^ (2 : ℝ) :=
    hsumL.tsum_le_tsum hpoint (by simpa using hsumR.mul_left (M ^ (2 : ℝ)))
  have hnorm : ‖ψV‖ ^ (2 : ℝ) ≤ (M * ‖ψ‖) ^ (2 : ℝ) := by
    have hL' : ‖ψV‖ ^ (2 : ℝ) = ∑' x, ‖ψV x‖ ^ (2 : ℝ) := by simpa using hL
    have hR' : ‖ψ‖ ^ (2 : ℝ) = ∑' x, ‖ψ x‖ ^ (2 : ℝ) := by simpa using hR
    rw [hL']
    have hmul : ∑' x, M ^ (2 : ℝ) * ‖ψ x‖ ^ (2 : ℝ) = M ^ (2 : ℝ) * ‖ψ‖ ^ (2 : ℝ) := by
      rw [tsum_mul_left, ← hR']
    rw [Real.mul_rpow hM0 (norm_nonneg _)]
    exact htsum.trans_eq hmul
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))
    (by norm_num : (0 : ℝ) < 2)).1 hnorm

@[category API, AMS 82]
lemma potentialOp_norm_le_one (ω : ℤ × ℤ → ℝ) :
    ‖potentialOp (clampUnit ω) ⟨1, abs_clampUnit_le ω⟩‖ ≤ 1 :=
  potentialOp_norm_le _ _ (by norm_num) (abs_clampUnit_le ω)

@[category API, AMS 82]
lemma inner_translate (d : ℤ × ℤ) (ψ φ : ℓ2Z2) :
    ⟪translateOp d ψ, φ⟫_ℂ = ⟪ψ, translateOp (-d) φ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hleft : ∑' x : ℤ × ℤ, ⟪translateOp d ψ x, φ x⟫_ℂ =
      ∑' x : ℤ × ℤ, ⟪ψ (x + d), φ x⟫_ℂ := by
    simp [translateOp_apply]
  have hright : ∑' x : ℤ × ℤ, ⟪ψ x, translateOp (-d) φ x⟫_ℂ =
      ∑' x : ℤ × ℤ, ⟪ψ x, φ (x + -d)⟫_ℂ := by
    simp [translateOp_apply]
  rw [hleft, hright]
  have hshift := (Equiv.addRight (-d)).tsum_eq fun x => ⟪ψ (x + d), φ x⟫_ℂ
  rw [← hshift]
  refine tsum_congr fun x => ?_
  simp [Equiv.addRight, add_assoc]

@[category API, AMS 82]
lemma adjacencyOp_isSymmetric : (adjacencyOp : ℓ2Z2 →ₗ[ℂ] ℓ2Z2).IsSymmetric := by
  intro ψ φ
  have hpair (d : ℤ × ℤ) :
      ⟪translateOp d ψ, φ⟫_ℂ + ⟪translateOp (-d) ψ, φ⟫_ℂ =
        ⟪ψ, translateOp d φ⟫_ℂ + ⟪ψ, translateOp (-d) φ⟫_ℂ := by
    rw [inner_translate, inner_translate]
    simp [add_comm]
  simp only [adjacencyOp, add_apply, ContinuousLinearMap.coe_coe,
    inner_add_left, inner_add_right]
  have h1 := hpair (1, 0)
  have h2 := hpair (0, 1)
  linear_combination h1 + h2

@[category API, AMS 82]
lemma potentialOp_isSymmetric (V : ℤ × ℤ → ℝ) (hV : ∃ M, ∀ x, |V x| ≤ M) :
    (potentialOp V hV : ℓ2Z2 →ₗ[ℂ] ℓ2Z2).IsSymmetric := by
  intro ψ φ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x => ?_
  simp [potentialOp_apply, RCLike.inner_apply, Complex.conj_ofReal]
  ring

@[category API, AMS 82]
lemma andersonHamiltonian_isSymmetric (lam : ℝ) (ω : ℤ × ℤ → ℝ) :
    (andersonHamiltonian lam ω : ℓ2Z2 →ₗ[ℂ] ℓ2Z2).IsSymmetric := by
  intro ψ φ
  have hA := adjacencyOp_isSymmetric ψ φ
  have hV := potentialOp_isSymmetric (clampUnit ω) ⟨1, abs_clampUnit_le ω⟩ ψ φ
  simp only [andersonHamiltonian, add_apply, smul_apply,
    ContinuousLinearMap.coe_coe, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right]
  have hA' : ⟪adjacencyOp ψ, φ⟫_ℂ = ⟪ψ, adjacencyOp φ⟫_ℂ := hA
  have hV' : ⟪potentialOp (clampUnit ω) ⟨1, abs_clampUnit_le ω⟩ ψ, φ⟫_ℂ =
      ⟪ψ, potentialOp (clampUnit ω) ⟨1, abs_clampUnit_le ω⟩ φ⟫_ℂ := hV
  rw [hA', hV']
  simp [Complex.conj_ofReal]

/-- The standard basis vector at a lattice site. -/
noncomputable def basisVec (v : ℤ × ℤ) : ℓ2Z2 :=
  lp.single 2 v (1 : ℂ)

@[category API, AMS 82]
lemma potentialOp_basisVec (V : ℤ × ℤ → ℝ) (hV : ∃ M, ∀ x, |V x| ≤ M) (v : ℤ × ℤ) :
    potentialOp V hV (basisVec v) = (V v : ℂ) • basisVec v := by
  ext x
  rw [potentialOp_apply]
  have hsmul (c : ℂ) (w : ℤ × ℤ) :
      (c • basisVec w) x = c * basisVec w x := by
    simp [basisVec, lp.coeFn_smul]
  by_cases hx : x = v
  · subst hx
    rw [hsmul]
  · rw [hsmul]
    simp [basisVec, lp.single_apply, Pi.single_eq_of_ne hx]

@[category API, AMS 82]
lemma basis_span_dense :
    (Submodule.span ℂ (Set.range basisVec)).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top, dense_iff_closure_eq]
  ext ψ
  constructor
  · intro _
    trivial
  · intro _
    have hsum := lp.hasSum_single (E := fun _ : ℤ × ℤ => ℂ) (p := 2) (by norm_num) ψ
    refine mem_closure_of_tendsto hsum ?_
    filter_upwards with s
    refine Submodule.sum_mem _ ?_
    intro v _
    have : lp.single 2 v (ψ v) = ψ v • basisVec v := by
      rw [basisVec, ← lp.single_smul]
      simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

/-- The uniform product measure is a probability measure. -/
@[category test, AMS 82]
theorem unifProductMeasure_isProbabilityMeasure :
    IsProbabilityMeasure unifProductMeasure := by
  dsimp [unifProductMeasure]
  infer_instance

/-- The Anderson Hamiltonian is self-adjoint. -/
@[category test, AMS 82]
theorem andersonHamiltonian_isSelfAdjoint (lam : ℝ) (ω : ℤ × ℤ → ℝ) :
    IsSelfAdjoint (andersonHamiltonian lam ω) :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 (andersonHamiltonian_isSymmetric lam ω)

/-- The Anderson Hamiltonian has operator norm at most $4 + |\lambda|$. -/
@[category test, AMS 82]
theorem andersonHamiltonian_norm_le (lam : ℝ) (ω : ℤ × ℤ → ℝ) :
    ‖andersonHamiltonian lam ω‖ ≤ 4 + |lam| := by
  have hA := adjacencyOp_norm_le
  have hV := potentialOp_norm_le_one ω
  calc
    ‖andersonHamiltonian lam ω‖ ≤ ‖adjacencyOp‖ + ‖(lam : ℂ) •
        potentialOp (clampUnit ω) ⟨1, abs_clampUnit_le ω⟩‖ := norm_add_le _ _
    _ ≤ ‖adjacencyOp‖ + ‖(lam : ℂ)‖ *
        ‖potentialOp (clampUnit ω) ⟨1, abs_clampUnit_le ω⟩‖ := by
          gcongr
          exact norm_smul_le (lam : ℂ)
            (potentialOp (clampUnit ω) ⟨1, abs_clampUnit_le ω⟩)
    _ ≤ 4 + |lam| * 1 := by
          have hlamC : ‖(lam : ℂ)‖ = |lam| := by simp [Complex.norm_real]
          rw [hlamC]
          gcongr
    _ = 4 + |lam| := by ring

/-- A bounded multiplication operator has pure point spectrum: the standard basis consists of
eigenvectors, and that basis is total in $\ell^2(\mathbb{Z}^2)$. -/
@[category test, AMS 82]
theorem potentialOp_hasPurePointSpectrum (V : ℤ × ℤ → ℝ) (hV : ∃ M, ∀ x, |V x| ≤ M) :
    HasPurePointSpectrum (potentialOp V hV) := by
  have hsub : Set.range basisVec ⊆
      {ψ : ℓ2Z2 | ∃ E : ℝ, potentialOp V hV ψ = (E : ℂ) • ψ} := by
    rintro _ ⟨v, rfl⟩
    exact ⟨V v, potentialOp_basisVec V hV v⟩
  have hspan :
      Submodule.span ℂ (Set.range basisVec) ≤
        Submodule.span ℂ {ψ : ℓ2Z2 | ∃ E : ℝ, potentialOp V hV ψ = (E : ℂ) • ψ} :=
    Submodule.span_mono hsub
  have hdense := basis_span_dense
  apply le_antisymm le_top
  rw [← hdense]
  exact Submodule.topologicalClosure_mono hspan

/-- **Two-dimensional Anderson localization.** For every disorder strength $\lambda > 0$, the
Anderson Hamiltonian on $\mathbb{Z}^2$ has pure point spectrum for almost every potential drawn
from the uniform product measure. This is Simon's Problem 2. -/
@[category research open, AMS 47 82]
theorem anderson_localization_2d_conjecture (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ ω ∂unifProductMeasure,
      HasPurePointSpectrum (andersonHamiltonian lam (clampUnit ω)) := by
  sorry

end AndersonLocalization2D
