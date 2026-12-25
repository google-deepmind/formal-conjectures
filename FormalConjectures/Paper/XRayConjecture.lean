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
# The X-ray conjecture (Bezdek–Zamfirescu 1994)

The X-ray number `X(K)` of a convex body `K ⊂ ℝ^d` (`d ≥ 2`) was introduced by P. Soltan (1972)
as the smallest number of lines through the origin such that for every point `p ∈ K`, the
translate of at least one of those lines through `p` intersects the interior of `K`.

Bezdek and Zamfirescu (1994) conjectured that `X(K) ≤ 3 · 2^(d - 2)` for every convex body
`K ⊂ ℝ^d` (`d ≥ 2`). The bound is known to hold in the plane (`d = 2`) and is sharp in every
dimension `d ≥ 2` (attained by the convex hull of the vertices of a `d`-cube outside a
`(d - 2)`-dimensional face), but remains open for all `d ≥ 3`.

*References:*
* [BZ94] Bezdek, K. and Zamfirescu, T. (1994). "A characterization of 3-dimensional convex sets
  with an infinite X-ray number." In: *Intuitive Geometry*, Coll. Math. Soc. J. Bolyai 63,
  North-Holland, Amsterdam, pp. 33--38.
* [MS99] Martini, H. and Soltan, V. (1999). "Combinatorial problems on the illumination of
  convex bodies." *Aequationes Math.* 57, pp. 121--152.
* [BK09] Bezdek, K. and Kiss, Gy. (2009). "On the X-ray number of almost smooth convex bodies
  and of convex bodies of constant width." *Canad. Math. Bull.* 52, pp. 342--348.
  [arXiv:0903.4830](https://arxiv.org/abs/0903.4830)
-/

@[expose] public section

open Set Metric

namespace XRayConjecture

/-- A **convex body** in `ℝ^d` is a compact convex set with nonempty interior. -/
def IsConvexBody {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- A point `p` is **X-rayed** in `K` along a nonzero direction `u` if the line
`{p + t • u | t ∈ ℝ}` intersects the interior of `K`. -/
def IsXRayedBy {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (u p : EuclideanSpace ℝ (Fin d)) : Prop :=
  u ≠ 0 ∧ ∃ t : ℝ, p + t • u ∈ interior K

/-- A finite set of directions `S` **X-rays** `K` if every point `p ∈ K` is X-rayed along
at least one direction `u ∈ S`. -/
def IsXRayedBySet {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ p ∈ K, ∃ u ∈ S, IsXRayedBy K u p

/-- `K` has **X-ray number at most `k`** if there exists a set of at most `k` directions
that X-rays `K`. -/
def HasXRayNumberLe {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) : Prop :=
  ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card ≤ k ∧ IsXRayedBySet K S

/--
**The X-ray conjecture (Bezdek–Zamfirescu 1994).**

Every convex body `K ⊂ ℝ^d` (`d ≥ 2`) has X-ray number at most `3 · 2^(d - 2)`.
-/
@[category research open, AMS 52]
theorem xray_conjecture (d : ℕ) (hd : 2 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K) :
    HasXRayNumberLe K (3 * 2 ^ (d - 2)) := by
  sorry

/--
**The planar case (`d = 2`): every planar convex body has X-ray number at most `3`.**

*References:* [BZ94], [MS99].
-/
@[category research solved, AMS 52]
theorem xray_conjecture.variants.plane
    (K : Set (EuclideanSpace ℝ (Fin 2))) (hK : IsConvexBody K) :
    HasXRayNumberLe K 3 := by
  sorry

/-- X-raying depends only on the line through the origin, not on the orientation of `u`. -/
@[category API, AMS 52]
theorem isXRayedBy_neg {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (u p : EuclideanSpace ℝ (Fin d)) :
    IsXRayedBy K (-u) p ↔ IsXRayedBy K u p := by
  constructor
  · rintro ⟨hu, t, ht⟩
    exact ⟨neg_ne_zero.mp hu, -t, by simpa using ht⟩
  · rintro ⟨hu, t, ht⟩
    exact ⟨neg_ne_zero.mpr hu, -t, by simpa using ht⟩

/-- Every interior point of `K` is X-rayed along any nonzero direction. -/
@[category API, AMS 52]
theorem isXRayedBy_of_mem_interior {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    {u p : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) (hp : p ∈ interior K) :
    IsXRayedBy K u p :=
  ⟨hu, 0, by simpa using hp⟩

/-- Monotonicity of `HasXRayNumberLe` in the upper bound `k`. -/
@[category API, AMS 52]
theorem hasXRayNumberLe_mono {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : HasXRayNumberLe K k₁) :
    HasXRayNumberLe K k₂ := by
  rcases h with ⟨S, hS, hX⟩
  exact ⟨S, hS.trans hk, hX⟩

/-- The closed Euclidean ball of positive radius `r` is a convex body. -/
@[category test, AMS 52]
theorem isConvexBody_closedBall {d : ℕ} {r : ℝ} (hr : 0 < r) :
    IsConvexBody (closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
  refine ⟨isCompact_closedBall 0 r, convex_closedBall 0 r, ?_⟩
  refine ⟨0, interior_mono ball_subset_closedBall ?_⟩
  rw [isOpen_ball.interior_eq]
  exact mem_ball_self hr

/-- The `d`-dimensional closed unit ball is X-rayed by the `d` standard basis directions
(hence its X-ray number is at most `d`). -/
@[category test, AMS 52]
theorem hasXRayNumberLe_closedBall {d : ℕ} (hd : 1 ≤ d) :
    HasXRayNumberLe (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) d := by
  classical
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i => EuclideanSpace.single i (1 : ℝ)
  refine ⟨Finset.univ.image e, ?_, ?_⟩
  · calc (Finset.univ.image e).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := Finset.card_fin d
  · intro p hp
    have hball_int : ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
        interior (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      simpa [isOpen_ball.interior_eq] using
        interior_mono (ball_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := 1))
    by_cases hp0 : p = 0
    · refine ⟨e ⟨0, hd⟩, Finset.mem_image_of_mem e (Finset.mem_univ _), ?_⟩
      refine isXRayedBy_of_mem_interior _ ?_ (hball_int ?_)
      · intro h
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x ⟨0, hd⟩) h
        simp [e, EuclideanSpace.single] at h0
      · rw [hp0]
        exact mem_ball_self zero_lt_one
    · have hex : ∃ i : Fin d, p i ≠ 0 := by
        by_contra h
        push Not at h
        apply hp0
        ext i
        exact h i
      rcases hex with ⟨i, hi⟩
      refine ⟨e i, Finset.mem_image_of_mem e (Finset.mem_univ _), ?_, -(p i), hball_int ?_⟩
      · intro h
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i) h
        simp [e, EuclideanSpace.single] at h0
      · rw [mem_ball_zero_iff]
        have hp_le : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.mp hp
        have hsq : ‖p + (-p i) • e i‖ ^ 2 < 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hnorm_p : ∑ j : Fin d, ‖p j‖ ^ 2 ≤ 1 := by
            rw [← EuclideanSpace.norm_sq_eq]
            nlinarith [norm_nonneg p]
          have hterm : ∑ j : Fin d, ‖(p + (-p i) • e i) j‖ ^ 2 =
              (∑ j : Fin d, ‖p j‖ ^ 2) - ‖p i‖ ^ 2 := by
            have hadd : (∑ j : Fin d, ‖(p + (-p i) • e i) j‖ ^ 2) + ‖p i‖ ^ 2 =
                ∑ j : Fin d, ‖p j‖ ^ 2 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                ← Finset.add_sum_erase _ (fun j => ‖p j‖ ^ 2) (Finset.mem_univ i)]
              have hi0 : (p + (-p i) • e i) i = 0 := by
                simp [e, EuclideanSpace.single]
              have hrest : ∑ j ∈ Finset.univ.erase i, ‖(p + (-p i) • e i) j‖ ^ 2 =
                  ∑ j ∈ Finset.univ.erase i, ‖p j‖ ^ 2 := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hji : j ≠ i := (Finset.mem_erase.mp hj).1
                simp [e, EuclideanSpace.single, hji]
              rw [hi0, hrest]
              simp [add_comm]
            linarith
          have hpos : 0 < ‖p i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
          linarith
        nlinarith [norm_nonneg (p + (-p i) • e i)]

/-- The X-ray conjecture holds for the closed Euclidean unit ball in every dimension `d ≥ 2`. -/
@[category test, AMS 52]
theorem xray_conjecture_closedBall {d : ℕ} (hd : 2 ≤ d) :
    HasXRayNumberLe (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (3 * 2 ^ (d - 2)) := by
  refine hasXRayNumberLe_mono _ ?_ (hasXRayNumberLe_closedBall (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  simp only [add_tsub_cancel_left]
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

end XRayConjecture
