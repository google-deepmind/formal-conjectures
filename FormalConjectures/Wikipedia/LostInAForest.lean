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
# Bellman's lost-in-a-forest problem

A hiker is lost in a forest whose shape and dimensions are known, but does not know the starting
point or the direction faced. **Bellman's lost-in-a-forest problem** (Bellman, 1956) asks for the
best escape route: a path, described relative to the hiker's starting position and orientation,
that is guaranteed to reach the boundary of the forest, and whose length is as small as possible.

The optimal escape length is known for some shapes. If the forest contains a $60^\circ$ rhombus
whose long diagonal is a diameter of the forest (for instance a disk), or is a semicircle, a
circular sector of angle at least $60^\circ$, or a regular polygon with more than three sides,
then walking in a straight line for a distance equal to the diameter is optimal. For an infinite
strip of width $w$ the optimal path is a "broadworm" of length about $2.2783\, w$. In general the
problem is open.

Here a path is a continuous curve $\gamma : [0, 1] \to \mathbb{R}^2$, and its length is its total
variation. The path is described in the hiker's own frame, so starting at $x$ and facing the
direction given by an angle $\theta$, the hiker visits the points
$x + R_\theta(\gamma(t) - \gamma(0))$. The path is an escape path for the forest $F$ when for every
starting point $x \in F$ and every orientation $\theta$ some visited point lies outside the
interior of $F$.

*References:*
- [Wikipedia: Bellman's lost-in-a-forest problem](https://en.wikipedia.org/wiki/Lost_in_a_forest)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- R. Bellman, *Minimization problem*, Research problems, Bull. Amer. Math. Soc. 62 (1956), 270.
- S. R. Finch and J. E. Wetzel, *Lost in a forest*, Amer. Math. Monthly 111 (2004), 645–654.
-/

@[expose] public section

open EuclideanGeometry Set

namespace LostInAForest

/-- The rotation of the plane by the angle θ. -/
noncomputable def rot (θ : ℝ) (p : ℝ²) : ℝ² :=
  !₂[Real.cos θ * p 0 - Real.sin θ * p 1, Real.sin θ * p 0 + Real.cos θ * p 1]

/-- Rotations preserve norms. -/
@[category API, AMS 52]
theorem rot_norm (θ : ℝ) (p : ℝ²) : ‖rot θ p‖ = ‖p‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [rot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    sq_abs]
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Rotations preserve distances. -/
@[category API, AMS 52]
theorem rot_dist (θ : ℝ) (p q : ℝ²) : dist (rot θ p) (rot θ q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  have h : rot θ p - rot θ q = rot θ (p - q) := by
    ext i; fin_cases i <;> simp [rot] <;> ring
  rw [h, rot_norm]

/-- The length of a curve γ on the time interval [0, 1], as its total variation. -/
noncomputable def pathLength (γ : ℝ → ℝ²) : ENNReal := eVariationOn γ (Icc 0 1)

/-- A constant curve has length zero. -/
@[category test, AMS 52]
theorem pathLength_const (c : ℝ²) : pathLength (fun _ => c) = 0 := by
  simp [pathLength, eVariationOn]

/-- The straight-line path from a to b, parametrised by [0, 1], has length dist a b. -/
@[category test, AMS 52]
theorem pathLength_segment (a b : ℝ²) :
    pathLength (fun t : ℝ => a + t • (b - a)) = ENNReal.ofReal (dist a b) := by
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨n, u, hu, hus⟩
    have hstep : ∀ i, edist (a + u (i + 1) • (b - a)) (a + u i • (b - a)) =
        ENNReal.ofReal (u (i + 1) - u i) * edist a b := by
      intro i
      have hmono : u i ≤ u (i + 1) := hu (Nat.le_succ i)
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (sub_nonneg.2 hmono)]
      congr 1
      rw [dist_eq_norm, dist_eq_norm]
      have hdiff : a + u (i + 1) • (b - a) - (a + u i • (b - a)) =
          (u (i + 1) - u i) • (b - a) := by
        module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hmono), norm_sub_rev b a]
    simp_rw [hstep]
    rw [← Finset.sum_mul]
    have htel : ∑ i ∈ Finset.range n, ENNReal.ofReal (u (i + 1) - u i) =
        ENNReal.ofReal (u n - u 0) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.2 (hu (Nat.le_succ i))),
        Finset.sum_range_sub u n]
    rw [htel]
    have h0 : 0 ≤ u 0 := (hus 0).1
    have h1 : u n ≤ 1 := (hus n).2
    calc ENNReal.ofReal (u n - u 0) * edist a b ≤ ENNReal.ofReal 1 * edist a b := by
          gcongr
          linarith
      _ = ENNReal.ofReal (dist a b) := by rw [ENNReal.ofReal_one, one_mul, edist_dist]
  · have h := eVariationOn.edist_le (fun t : ℝ => a + t • (b - a))
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    simpa [pathLength, edist_dist] using h

/-- The position at time t of a hiker who starts at x, faces the direction given by the angle θ,
and follows the path γ (described in the hiker's own frame). -/
noncomputable def trajectory (γ : ℝ → ℝ²) (x : ℝ²) (θ t : ℝ) : ℝ² :=
  x + rot θ (γ t - γ 0)

/-- γ is an *escape path* for the forest F: it is continuous on [0, 1], and for every starting
point x ∈ F and every orientation θ, at some time t ∈ [0, 1] the hiker is outside the interior
of F (that is, has reached the boundary or left the forest). -/
def IsEscapePath (F : Set ℝ²) (γ : ℝ → ℝ²) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧
  ∀ x ∈ F, ∀ θ : ℝ, ∃ t ∈ Icc (0 : ℝ) 1, trajectory γ x θ t ∉ interior F

/-- The lengths of the escape paths for the forest F. -/
noncomputable def escapeLengths (F : Set ℝ²) : Set ENNReal :=
  {l | ∃ γ : ℝ → ℝ², IsEscapePath F γ ∧ pathLength γ = l}

/-- The optimal escape length for the forest F: the infimum of the lengths of escape paths.
If no escape path exists (for instance if F is the whole plane) this is ∞. -/
noncomputable def lostInForestLength (F : Set ℝ²) : ENNReal := sInf (escapeLengths F)

/-- If the forest has empty interior, the hiker starts outside the interior, so the constant path
is an escape path and the optimal escape length is 0. -/
@[category test, AMS 52]
theorem lostInForestLength_of_interior_empty {F : Set ℝ²} (hF : interior F = ∅) :
    lostInForestLength F = 0 := by
  have hmem : (0 : ENNReal) ∈ escapeLengths F := by
    refine ⟨fun _ => 0, ⟨continuousOn_const, ?_⟩, pathLength_const _⟩
    intro x _ θ
    exact ⟨0, by simp, by simp [hF]⟩
  exact le_antisymm (sInf_le hmem) bot_le



/-- Two points of the interior of a bounded set are less than the diameter apart: from an interior
point one can move a little further away from the other point while staying in the set. -/
@[category API, AMS 52]
theorem dist_lt_diam_of_mem_interior {F : Set ℝ²} (hF : Bornology.IsBounded F) {x y : ℝ²}
    (hx : x ∈ interior F) (hy : y ∈ interior F) : dist x y < Metric.diam F := by
  have hxF : x ∈ F := interior_subset hx
  have hyF : y ∈ F := interior_subset hy
  have hle : dist x y ≤ Metric.diam F := Metric.dist_le_diam_of_mem hF hxF hyF
  rcases hle.lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  by_cases hxy : x = y
  · have hd0 : Metric.diam F = 0 := by rw [← h, hxy, dist_self]
    have hy1 : y + !₂[(ε / 2 : ℝ), 0] ∈ F := by
      apply hball
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      have hn : ‖y + !₂[(ε / 2 : ℝ), 0] - y‖ = ε / 2 := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
        linarith
      rw [norm_sub_rev, hn]; linarith
    have hdist := Metric.dist_le_diam_of_mem hF hyF hy1
    rw [hd0, dist_comm, dist_eq_norm] at hdist
    have hn : ‖y + !₂[(ε / 2 : ℝ), 0] - y‖ = ε / 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
      linarith
    rw [hn] at hdist
    linarith
  · have hd : 0 < dist x y := dist_pos.2 hxy
    set c : ℝ := ε / (2 * dist x y) with hc
    have hcpos : 0 < c := by positivity
    set z : ℝ² := y + c • (y - x) with hz
    have hzx : z - x = (1 + c) • (y - x) := by rw [hz]; module
    have hdistz : dist x z = dist x y + ε / 2 := by
      rw [dist_comm x z, dist_eq_norm, hzx, norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
        dist_comm y x]
      rw [abs_of_nonneg (by linarith)]
      rw [hc]
      field_simp
    have hzF : z ∈ F := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, hz]
      have hnorm : ‖y + c • (y - x) - y‖ = c * dist x y := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos, ← dist_eq_norm,
          dist_comm y x]
      rw [hnorm, hc]
      field_simp
      linarith
    have hdist := Metric.dist_le_diam_of_mem hF hxF hzF
    rw [hdistz, ← h] at hdist
    linarith


/-- The straight path of length equal to the diameter of F, starting at the origin and going
along the first axis. -/
noncomputable def diameterPath (F : Set ℝ²) : ℝ → ℝ² := fun t => t • !₂[(Metric.diam F : ℝ), 0]

@[category API, AMS 52]
theorem diameterPath_zero (F : Set ℝ²) : diameterPath F 0 = 0 := by simp [diameterPath]

@[category API, AMS 52]
theorem norm_diameterVector (F : Set ℝ²) : ‖(!₂[(Metric.diam F : ℝ), 0] : ℝ²)‖ = Metric.diam F := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_nonneg (Metric.diam_nonneg (s := F))]

/-- For a bounded forest, walking in a straight line for a distance equal to the diameter is an
escape path. -/
@[category API, AMS 52]
theorem isEscapePath_diameterPath {F : Set ℝ²} (hF : Bornology.IsBounded F) :
    IsEscapePath F (diameterPath F) := by
  refine ⟨?_, ?_⟩
  · exact (continuous_id.smul continuous_const).continuousOn
  intro x hx θ
  by_cases hxint : x ∈ interior F
  swap
  · refine ⟨0, by simp, ?_⟩
    have h0 : trajectory (diameterPath F) x θ 0 = x := by simp [trajectory, rot]
    rwa [h0]
  refine ⟨1, by simp, ?_⟩
  intro hend
  have hdist : dist x (trajectory (diameterPath F) x θ 1) = Metric.diam F := by
    rw [trajectory, diameterPath_zero, sub_zero]
    simp only [diameterPath, one_smul]
    rw [dist_eq_norm]
    have hx' : x - (x + rot θ !₂[(Metric.diam F : ℝ), 0]) = - rot θ !₂[(Metric.diam F : ℝ), 0] := by
      abel
    rw [hx', norm_neg, rot_norm, norm_diameterVector]
  have := dist_lt_diam_of_mem_interior hF hxint hend
  linarith

/-- For a bounded forest, the optimal escape length is at most the diameter. -/
@[category test, AMS 52]
theorem lostInForestLength_le_diam {F : Set ℝ²} (hF : Bornology.IsBounded F) :
    lostInForestLength F ≤ ENNReal.ofReal (Metric.diam F) := by
  apply sInf_le
  refine ⟨diameterPath F, isEscapePath_diameterPath hF, ?_⟩
  have h := pathLength_segment 0 !₂[(Metric.diam F : ℝ), 0]
  have heq : diameterPath F = fun t : ℝ => 0 + t • (!₂[(Metric.diam F : ℝ), 0] - 0) := by
    funext t; simp [diameterPath]
  rw [heq, h, dist_comm, dist_zero_right, norm_diameterVector]


/-- The distance travelled between the start and any time is at most the length of the path. -/
@[category API, AMS 52]
theorem dist_le_pathLength {γ : ℝ → ℝ²} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (dist (γ 0) (γ t)) ≤ pathLength γ := by
  have h := eVariationOn.edist_le γ (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) ht
  rw [edist_dist] at h
  exact h

/-- If the forest contains a closed disk of radius r, then every escape path has length at least
r: a hiker starting at the centre must travel at least r to leave the interior. -/
@[category test, AMS 52]
theorem le_lostInForestLength_of_closedBall_subset {F : Set ℝ²} {c : ℝ²} {r : ℝ} (hr : 0 ≤ r)
    (hball : Metric.closedBall c r ⊆ F) : ENNReal.ofReal r ≤ lostInForestLength F := by
  apply le_sInf
  rintro l ⟨γ, hγ, rfl⟩
  have hc : c ∈ F := hball (Metric.mem_closedBall_self hr)
  obtain ⟨t, ht, hout⟩ := hγ.2 c hc 0
  have hdist : r ≤ dist c (trajectory γ c 0 t) := by
    by_contra hlt
    push Not at hlt
    apply hout
    have hsub : Metric.ball c r ⊆ interior F :=
      interior_maximal (Metric.ball_subset_closedBall.trans hball) Metric.isOpen_ball
    exact hsub (Metric.mem_ball.2 (by rwa [dist_comm]))
  have htraj : dist c (trajectory γ c 0 t) = dist (γ 0) (γ t) := by
    rw [trajectory, dist_eq_norm, dist_eq_norm]
    have hrot : rot 0 (γ t - γ 0) = γ t - γ 0 := by ext i; fin_cases i <;> simp [rot]
    rw [hrot]
    have hcc : c - (c + (γ t - γ 0)) = -(γ t - γ 0) := by abel
    rw [hcc, norm_neg, norm_sub_rev]
  rw [htraj] at hdist
  exact (ENNReal.ofReal_le_ofReal hdist).trans (dist_le_pathLength ht)


/-- The answer to Bellman's lost-in-a-forest problem for a given forest. -/
noncomputable def lost_in_a_forest.answer : Set ℝ² → ENNReal := sorry

/--
**Bellman's lost-in-a-forest problem.**

A hiker lost in a forest F of known shape and size, but unknown starting point and orientation,
wants a route that is guaranteed to lead out of the forest. What is the least length of such a
route, that is, the infimum of the lengths of the escape paths for F?

The value is known for several shapes, for example it equals the diameter for a disk, but it is
open in general.
-/
@[category research open, question value, AMS 52]
theorem lost_in_a_forest (F : Set ℝ²) : lostInForestLength F = lost_in_a_forest.answer F := by
  sorry

end LostInAForest
