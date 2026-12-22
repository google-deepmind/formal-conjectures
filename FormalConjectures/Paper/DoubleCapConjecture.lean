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
# Witsenhausen's problem and the Double Cap Conjecture

In 1974, H. S. Witsenhausen asked for the maximum possible normalized surface measure $\alpha(n)$
of a measurable subset $A$ of the unit sphere $S^{n-1} \subset \mathbb{R}^n$ containing no pair
of orthogonal vectors. The union of two antipodal open spherical caps of angular radius $\pi/4$
contains no orthogonal pair, and Gil Kalai's **Double Cap Conjecture** asserts that this
construction is extremal in every dimension $n \ge 2$. Witsenhausen proved $\alpha(n) \le 1/n$
and confirmed the conjecture for $n = 2$ ($\alpha(2) = 1/2$); it remains open for all $n \ge 3$.

Here we express the normalized $(n-1)$-dimensional spherical surface measure of $A \subseteq S^{n-1}$
equivalently as the ratio of the $n$-dimensional Lebesgue volume of the radial cone
$\{v \in \mathbb{R}^n \mid 0 < \|v\| \le 1,\, v/\|v\| \in A\}$ to the volume of the unit ball.

*References:*
* [Wi74] Witsenhausen, H. S. (1974). "Spherical sets without orthogonal point pairs."
  *Amer. Math. Monthly* 81(10), pp. 1101--1102.
* [DP16] DeCorte, E. and Pikhurko, O. (2016). "Spherical sets avoiding a prescribed set of angles."
  *Int. Math. Res. Not. IMRN* 2016(20), pp. 6095--6117.
* [OPG] [Open Problem Garden: The Double Cap Conjecture](https://www.openproblemgarden.org/op/the_double_cap_conjecture)
-/

@[expose] public section

namespace DoubleCapConjecture

open MeasureTheory

/-- A subset $A$ of $\mathbb{R}^n$ is *orthogonality-free* if no two vectors in $A$ are
orthogonal. -/
def IsOrthogonalityFree {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, @inner ℝ _ _ x y ≠ 0

/-- The radial cone over a subset $A \subseteq S^{n-1}$ inside the closed unit ball of
$\mathbb{R}^n$: all nonzero vectors $v$ with $\|v\| \le 1$ whose unit projection
$\|v\|^{-1} v$ lies in $A$. -/
def sphereCone (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | v ≠ 0 ∧ ‖v‖ ≤ 1 ∧ (‖v‖⁻¹ • v) ∈ A}

/-- The normalized $(n-1)$-dimensional spherical measure of $A \subseteq S^{n-1}$, computed as
the ratio of the $n$-dimensional Lebesgue volume of its radial cone to the volume of the closed
unit ball. -/
noncomputable def normalizedSphereMeasure {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (volume (sphereCone n A) /
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- The open double spherical cap of angular radius $\pi/4$ centered at $\pm e$:
$\{x \in S^{n-1} \mid |\langle x, e \rangle| > 1/\sqrt{2}\}$. -/
def doubleCap {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
    1 / Real.sqrt 2 < |@inner ℝ _ _ x e|}

/-- **The Double Cap Conjecture (Witsenhausen's problem).**
For every dimension $n \ge 2$, every unit vector $e \in S^{n-1}$, and every measurable
orthogonality-free subset $A \subseteq S^{n-1}$, the normalized spherical measure of $A$ is at
most the normalized spherical measure of the open double cap of angular radius $\pi/4$. -/
@[category research open, AMS 52]
theorem double_cap_conjecture (n : ℕ) (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n)) (he : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (A : Set (EuclideanSpace ℝ (Fin n)))
    (hA_sub : A ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hA_meas : MeasurableSet A) (hA_orth : IsOrthogonalityFree A) :
    normalizedSphereMeasure A ≤ normalizedSphereMeasure (doubleCap e) := by
  sorry

/-- For any unit vector $e \in S^{n-1}$, the open double cap of angular radius $\pi/4$ contains
no pair of orthogonal vectors. -/
@[category test, AMS 52]
theorem doubleCap_isOrthogonalityFree {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n)) (he : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    IsOrthogonalityFree (doubleCap e) := by
  intro x hx y hy hxy
  have he_norm : ‖e‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using he
  have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx.1
  have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy.1
  have hx_cap : 1 / Real.sqrt 2 < |@inner ℝ _ _ x e| := hx.2
  have hy_cap : 1 / Real.sqrt 2 < |@inner ℝ _ _ y e| := hy.2
  set a : ℝ := @inner ℝ _ _ x e
  set b : ℝ := @inner ℝ _ _ y e
  set x' : EuclideanSpace ℝ (Fin n) := x - a • e
  set y' : EuclideanSpace ℝ (Fin n) := y - b • e
  have he_inner : @inner ℝ _ _ e e = 1 := by
    rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hx'_sq : ‖x'‖ ^ 2 = 1 - a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [x', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hx_norm, he_norm]
    have hcomm : @inner ℝ _ _ e x = a := real_inner_comm x e
    rw [hcomm]
    ring
  have hy'_sq : ‖y'‖ ^ 2 = 1 - b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [y', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hy_norm, he_norm]
    have hcomm : @inner ℝ _ _ e y = b := real_inner_comm y e
    rw [hcomm]
    ring
  have h_decomp : @inner ℝ _ _ x' y' = - (a * b) := by
    simp only [x', y', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hxy, he_inner]
    have hcomm : @inner ℝ _ _ e y = b := real_inner_comm y e
    rw [hcomm]
    ring
  have hcs : |a * b| ≤ ‖x'‖ * ‖y'‖ := by
    have h := abs_real_inner_le_norm x' y'
    rwa [h_decomp, abs_neg] at h
  have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  have ha_sq : 1 / 2 < a ^ 2 := by
    have h1 : (1 / Real.sqrt 2) ^ 2 < |a| ^ 2 :=
      sq_lt_sq' (by linarith [abs_nonneg a, show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]) hx_cap
    rwa [hsq2, sq_abs] at h1
  have hb_sq : 1 / 2 < b ^ 2 := by
    have h1 : (1 / Real.sqrt 2) ^ 2 < |b| ^ 2 :=
      sq_lt_sq' (by linarith [abs_nonneg b, show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]) hy_cap
    rwa [hsq2, sq_abs] at h1
  have hcs_sq : (a * b) ^ 2 ≤ ‖x'‖ ^ 2 * ‖y'‖ ^ 2 := by
    have h1 : |a * b| ^ 2 ≤ (‖x'‖ * ‖y'‖) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (a * b), mul_nonneg (norm_nonneg x') (norm_nonneg y')]) hcs
    simpa [sq_abs, mul_pow] using h1
  rw [hx'_sq, hy'_sq] at hcs_sq
  nlinarith

/-- The open double cap is measurable. -/
@[category test, AMS 52]
theorem doubleCap_measurableSet {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) :
    MeasurableSet (doubleCap e) := by
  have h1 : MeasurableSet (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.isClosed_sphere.measurableSet
  have h2 : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 1 / Real.sqrt 2 < |@inner ℝ _ _ x e|} :=
    isOpen_lt continuous_const (continuous_abs.comp (continuous_id.inner continuous_const))
      |>.measurableSet
  exact h1.inter h2

/-- The normalized spherical measure of the empty set is $0$. -/
@[category test, AMS 52]
theorem normalizedSphereMeasure_empty (n : ℕ) :
    normalizedSphereMeasure (∅ : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  have h : sphereCone n (∅ : Set (EuclideanSpace ℝ (Fin n))) = ∅ := by
    ext v; simp [sphereCone]
  simp [normalizedSphereMeasure, h]

/-- The normalized spherical measure of the entire unit sphere $S^{n-1}$ is $1$ for $n \ge 1$. -/
@[category test, AMS 52]
theorem normalizedSphereMeasure_sphere (n : ℕ) (hn : 0 < n) :
    normalizedSphereMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = 1 := by
  have hcone : sphereCone n (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0} := by
    ext v
    simp only [sphereCone, Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right,
      Set.mem_sdiff, Metric.mem_closedBall, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hv, hle, _⟩
      exact ⟨hle, hv⟩
    · rintro ⟨hle, hv⟩
      refine ⟨hv, hle, ?_⟩
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hvol_zero : volume ({0} : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
    measure_singleton 0
  have hvol_eq : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}) =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [measure_sdiff_null hvol_zero]
  have hpos : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
    (Metric.measure_closedBall_pos volume 0 one_pos).ne'
  have htop : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  rw [normalizedSphereMeasure, hcone, hvol_eq, ENNReal.div_self hpos htop, ENNReal.toReal_one]

/-- Every subset of $S^{n-1}$ has normalized spherical measure at most $1$. -/
@[category test, AMS 52]
theorem normalizedSphereMeasure_le_one {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    normalizedSphereMeasure A ≤ 1 := by
  have hsub : sphereCone n A ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro v hv
    simpa [Metric.mem_closedBall, dist_zero_right] using hv.2.1
  have hle : volume (sphereCone n A) ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := measure_mono hsub
  have hdiv : volume (sphereCone n A) /
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≤ 1 :=
    ENNReal.div_le_of_le_mul (by simpa using hle)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hdiv)

/-- For any unit vector $e \in S^{n-1}$, the open double cap has strictly positive normalized
spherical measure. -/
@[category test, AMS 52]
theorem normalizedSphereMeasure_doubleCap_pos {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n)) (he : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < normalizedSphereMeasure (doubleCap e) := by
  have he_norm : ‖e‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using he
  have he_inner : @inner ℝ _ _ e e = 1 := by
    rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hball_sub : Metric.ball ((1 / 2 : ℝ) • e) (1 / 20) ⊆ sphereCone n (doubleCap e) := by
    intro v hv
    rw [Metric.mem_ball, dist_eq_norm] at hv
    set d := v - (1 / 2 : ℝ) • e
    have hd_norm : ‖d‖ < 1 / 20 := hv
    have hv_eq : v = (1 / 2 : ℝ) • e + d := by simp [d]
    have hhalf_norm : ‖(1 / 2 : ℝ) • e‖ = 1 / 2 := by
      rw [norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    have hv_pos : 0 < ‖v‖ := by
      have h1 : ‖(1 / 2 : ℝ) • e‖ - ‖d‖ ≤ ‖(1 / 2 : ℝ) • e + d‖ :=
        norm_sub_norm_le ((1 / 2 : ℝ) • e) (-d) |> fun h => by simpa [sub_neg_eq_add] using h
      rw [← hv_eq, hhalf_norm] at h1
      linarith
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp hv_pos.ne'
    have hv_le : ‖v‖ ≤ 11 / 20 := by
      have h1 : ‖v‖ ≤ ‖(1 / 2 : ℝ) • e‖ + ‖d‖ := by
        rw [hv_eq]; exact norm_add_le _ _
      rw [hhalf_norm] at h1
      linarith
    refine ⟨hv_ne, by linarith, ?_, ?_⟩
    · simp only [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hv_pos.ne']
    · have hinner_d : |@inner ℝ _ _ d e| ≤ ‖d‖ := by
        have h := abs_real_inner_le_norm d e
        rwa [he_norm, mul_one] at h
      have hinner_v : 9 / 20 < @inner ℝ _ _ v e := by
        have h1 : @inner ℝ _ _ v e = 1 / 2 + @inner ℝ _ _ d e := by
          rw [hv_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real, he_inner, mul_one]
        linarith [(abs_le.mp hinner_d).1]
      have hinner_unit : ‖v‖⁻¹ * (9 / 20) < |@inner ℝ _ _ (‖v‖⁻¹ • v) e| := by
        rw [inner_smul_left, RCLike.conj_to_real, abs_of_pos (mul_pos (inv_pos.mpr hv_pos) (by linarith))]
        exact mul_lt_mul_of_pos_left hinner_v (inv_pos.mpr hv_pos)
      have hsqrt : 1 / Real.sqrt 2 < ‖v‖⁻¹ * (9 / 20) := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have hstep : ‖v‖ < (9 / 20 : ℝ) * Real.sqrt 2 := by
          have hsq : (11 / 20 : ℝ) ^ 2 < ((9 / 20 : ℝ) * Real.sqrt 2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
            norm_num
          have h11 : (11 / 20 : ℝ) < (9 / 20 : ℝ) * Real.sqrt 2 :=
            by nlinarith [Real.sqrt_nonneg 2]
          linarith
        calc (1 : ℝ) = ‖v‖⁻¹ * ‖v‖ := (inv_mul_cancel₀ hv_pos.ne').symm
          _ < ‖v‖⁻¹ * ((9 / 20 : ℝ) * Real.sqrt 2) :=
            mul_lt_mul_of_pos_left hstep (inv_pos.mpr hv_pos)
          _ = ‖v‖⁻¹ * (9 / 20) * Real.sqrt 2 := by ring
      linarith
  have hcone_pos : 0 < volume (sphereCone n (doubleCap e)) :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume _ (by norm_num)) (measure_mono hball_sub)
  have hball_top : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  have hcone_top : volume (sphereCone n (doubleCap e)) ≠ ⊤ := by
    have hsub : sphereCone n (doubleCap e) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      fun v hv => by simpa [Metric.mem_closedBall, dist_zero_right] using hv.2.1
    exact (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top).ne
  have hdiv_pos : 0 < volume (sphereCone n (doubleCap e)) /
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.div_pos hcone_pos.ne' hball_top
  have hdiv_top : volume (sphereCone n (doubleCap e)) /
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
    ENNReal.div_ne_top hcone_top (Metric.measure_closedBall_pos volume 0 one_pos).ne'
  exact ENNReal.toReal_pos hdiv_pos.ne' hdiv_top

end DoubleCapConjecture
