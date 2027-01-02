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
# Danzer's problem

A set $\mathfrak{D} \subset \mathbb{R}^n$ has the *Danzer property* if it meets every convex body of
volume $1$, and it has *finite density* if
$$\limsup_{T \to \infty} \frac{\#(\mathfrak{D} \cap B(\mathbf{0}, T))}{T^n} < \infty.$$

**Danzer's problem** (Danzer, 1965) asks whether, in dimension $n \ge 2$, there is a set of finite
density with the Danzer property. The problem is open in every dimension $n \ge 2$. It is
conjectured by some authors that no such set exists.

The requirement that the volume be $1$ is immaterial: scaling shows that it may be replaced by any
fixed positive volume. By John's theorem, the problem is equivalent to the same question with
"convex body" replaced by "box" (a rectangular parallelepiped in some orthonormal frame).

Conway's dead fly problem, formalised in `FormalConjectures/Other/DeadFly.lean`, is a variant in
the plane in which finite density is replaced by the stronger condition of uniform discreteness.

*References:*
- [Wikipedia: Danzer set](https://en.wikipedia.org/wiki/Danzer_set)
- F. Adiceam,
  *Around the Danzer problem and the construction of dense forests*,
  L'Enseign. Math. 68 (2022), 25–60. [arXiv:2010.06756](https://arxiv.org/abs/2010.06756)
- R. P. Bambah and A. C. Woods, *On a problem of Danzer*, Pacific J. Math. 37 (1971), 295–301.
- Y. Solomon and B. Weiss, *Dense forests and Danzer sets*, Ann. Sci. Éc. Norm. Supér. 49 (2016),
  1053–1074.
-/

@[expose] public section

namespace DanzerProblem

open MeasureTheory Filter Pointwise

/-- Euclidean space $\mathbb{R}^n$. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A **convex body** is a compact convex set with nonempty interior. -/
@[category API, AMS 52]
def IsConvexBody {n : ℕ} (K : Set (Space n)) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- $\mathfrak{D}$ has the **Danzer property** if it meets every convex body of volume $1$. -/
@[category API, AMS 52]
def HasDanzerProperty {n : ℕ} (D : Set (Space n)) : Prop :=
  ∀ K : Set (Space n), IsConvexBody K → volume K = 1 → (D ∩ K).Nonempty

/-- The number of points of $\mathfrak{D}$ in the closed ball of radius $T$ centred at the origin,
as an extended natural number (so that infinite intersections are counted as $\infty$). -/
@[category API, AMS 52]
noncomputable def pointCount {n : ℕ} (D : Set (Space n)) (T : ℝ) : ℕ∞ :=
  (D ∩ Metric.closedBall 0 T).encard

/-- $\mathfrak{D}$ has **finite density** if
$\limsup_{T \to \infty} \#(\mathfrak{D} \cap B(\mathbf{0}, T)) / T^n < \infty$. -/
@[category API, AMS 52]
noncomputable def HasFiniteDensity {n : ℕ} (D : Set (Space n)) : Prop :=
  limsup (fun T : ℝ => (pointCount D T : ENNReal) / ENNReal.ofReal (T ^ n)) atTop < ⊤

/--
**Danzer's problem (1965).** In every dimension $n \ge 2$, does there exist a set of finite
density in $\mathbb{R}^n$ that meets every convex body of volume $1$?

This is stated as the existence claim; whether it holds is unknown.
-/
@[category research open, question, AMS 52]
theorem danzer_problem (n : ℕ) (hn : 2 ≤ n) :
    ∃ D : Set (Space n), HasFiniteDensity D ∧ HasDanzerProperty D := by
  sorry

/-- The closed unit ball is a convex body. -/
@[category test, AMS 52]
theorem isConvexBody_closedUnitBall (n : ℕ) :
    IsConvexBody (Metric.closedBall (0 : Space n) 1) :=
  ⟨convex_closedBall _ _, isCompact_closedBall _ _,
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self one_pos)⟩⟩

/-- The whole space has the Danzer property. -/
@[category test, AMS 52]
theorem hasDanzerProperty_univ (n : ℕ) : HasDanzerProperty (Set.univ : Set (Space n)) := by
  intro K _ hv
  rw [Set.univ_inter]
  by_contra hK
  rw [Set.not_nonempty_iff_eq_empty] at hK
  simp [hK] at hv

/-- The empty set has finite density. -/
@[category test, AMS 52]
theorem hasFiniteDensity_empty (n : ℕ) : HasFiniteDensity (∅ : Set (Space n)) := by
  have h : (fun T : ℝ => (pointCount (∅ : Set (Space n)) T : ENNReal) / ENNReal.ofReal (T ^ n)) =
      fun _ => 0 := by
    funext T
    simp [pointCount]
  rw [HasFiniteDensity, h, limsup_const]
  exact ENNReal.zero_lt_top

/-- A finite set has finite density. -/
@[category test, AMS 52]
theorem hasFiniteDensity_of_finite {n : ℕ} {D : Set (Space n)} (hD : D.Finite) :
    HasFiniteDensity D := by
  have hbound : ∀ T : ℝ,
      (pointCount D T : ENNReal) / ENNReal.ofReal (T ^ n) ≤
        if 1 ≤ T then (D.encard : ENNReal) else ⊤ := by
    intro T
    split_ifs with hT
    · have h1 : (1 : ENNReal) ≤ ENNReal.ofReal (T ^ n) := by
        rw [ENNReal.one_le_ofReal]
        exact one_le_pow₀ hT
      calc (pointCount D T : ENNReal) / ENNReal.ofReal (T ^ n)
          ≤ (pointCount D T : ENNReal) / 1 := ENNReal.div_le_div_left h1 _
        _ = (pointCount D T : ENNReal) := div_one _
        _ ≤ (D.encard : ENNReal) := by
            exact_mod_cast Set.encard_mono Set.inter_subset_left
      -- division by a number at least 1 does not increase the value
    · exact le_top
  refine lt_of_le_of_lt (limsup_le_limsup (Eventually.of_forall hbound)) ?_
  rw [limsup_congr (eventually_ge_atTop (1 : ℝ) |>.mono fun T hT => ite_eq_left hT), limsup_const]
  exact_mod_cast hD.encard_lt_top

/-- The empty set does not have the Danzer property, provided that some convex body of volume $1$
exists; this is recorded here through the unit ball scaled to volume $1$ in dimension $n \ge 1$. -/
@[category test, AMS 52]
theorem exists_isConvexBody_volume_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : Set (Space n), IsConvexBody K ∧ volume K = 1 := by
  have : Nontrivial (Space n) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  set B := Metric.closedBall (0 : Space n) 1 with hB
  set v := volume B with hv
  have hv0 : v ≠ 0 := (Metric.measure_closedBall_pos volume 0 one_pos).ne'
  have hvt : v ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  set c : ℝ := (v.toReal ^ ((n : ℝ)⁻¹))⁻¹ with hc
  have hvpos : 0 < v.toReal := ENNReal.toReal_pos hv0 hvt
  have hcpos : 0 < c := inv_pos.2 (Real.rpow_pos_of_pos hvpos _)
  refine ⟨(fun x => c • x) '' B, ?_, ?_⟩
  · refine ⟨(convex_closedBall _ _).smul c, (isCompact_closedBall _ _).image (continuous_const_smul c),
      ?_⟩
    have himg : interior ((fun x : Space n => c • x) '' B) =
        (fun x : Space n => c • x) '' interior B := by
      have := ((Homeomorph.smulOfNeZero c hcpos.ne' : Space n ≃ₜ Space n)).image_interior B
      simpa [Homeomorph.smulOfNeZero_apply] using this.symm
    rw [himg]
    exact (isConvexBody_closedUnitBall n).2.2.image _
  · rw [show (fun x : Space n => c • x) '' B = c • B from (Set.image_smul).symm,
      Measure.addHaar_smul, finrank_euclideanSpace_fin, ← hv]
    have hcn : c ^ n * v.toReal = 1 := by
      rw [hc, inv_pow, ← Real.rpow_natCast (v.toReal ^ ((n : ℝ)⁻¹)) n,
        ← Real.rpow_mul hvpos.le, inv_mul_cancel₀ (by exact_mod_cast (show n ≠ 0 by omega)),
        Real.rpow_one, inv_mul_cancel₀ hvpos.ne']
    rw [abs_of_pos (pow_pos hcpos n), ← ENNReal.ofReal_toReal hvt,
      ← ENNReal.ofReal_mul (pow_nonneg hcpos.le n), hcn,
      ENNReal.ofReal_one]

/-- The empty set does not have the Danzer property in dimension $n \ge 1$. -/
@[category test, AMS 52]
theorem not_hasDanzerProperty_empty {n : ℕ} (hn : 1 ≤ n) :
    ¬ HasDanzerProperty (∅ : Set (Space n)) := by
  intro h
  obtain ⟨K, hK, hv⟩ := exists_isConvexBody_volume_one hn
  obtain ⟨x, hx⟩ := h K hK hv
  exact hx.1

end DanzerProblem
