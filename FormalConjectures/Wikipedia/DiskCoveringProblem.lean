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
# The disk covering problem

The *disk covering problem* asks for the smallest radius $r(n)$ such that $n$ disks of radius
$r(n)$ can be arranged so as to cover the closed unit disk.

The exact value of $r(n)$ is known for a few small $n$, for example $r(1) = r(2) = 1$,
$r(3) = \sqrt 3 / 2$, $r(4) = \sqrt 2 / 2$ and $r(7) = 1/2$, but is open in general.

*References:*
- [Wikipedia: Disk covering problem](https://en.wikipedia.org/wiki/Disk_covering_problem)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- R. Kershner, *The number of circles covering a set*, American Journal of Mathematics 61
  (1939), 665–671.
- E. Friedman, *Circles Covering Circles*, https://erich-friedman.github.io/packing/circovcir/
-/

@[expose] public section

open scoped EuclideanGeometry

namespace DiskCoveringProblem

/-- The closed unit disk in the plane. -/
def unitDisk : Set ℝ² := Metric.closedBall 0 1

/-- `n` closed disks of radius `r`, with the given centers, cover the closed unit disk. -/
def CoversWith (n : ℕ) (r : ℝ) (c : Fin n → ℝ²) : Prop :=
  unitDisk ⊆ ⋃ i, Metric.closedBall (c i) r

/-- The smallest radius `r` such that `n` disks of radius `r` can cover the closed unit disk. -/
noncomputable def diskCoveringRadius (n : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ c : Fin n → ℝ², CoversWith n r c}

/-- The answer to the disk covering problem. -/
def disk_covering_problem.answer : ℕ → ℝ := sorry

/--
**The disk covering problem.** What is the smallest radius $r(n)$ such that $n$ disks of radius
$r(n)$ can cover the closed unit disk?
-/
@[category research open, question value, AMS 52]
theorem disk_covering_problem (n : ℕ) (hn : 1 ≤ n) :
    diskCoveringRadius n = disk_covering_problem.answer n := by
  sorry


/-- The point with coordinates $(a, b)$. -/
@[category API, AMS 52]
def pt (a b : ℝ) : ℝ² := !₂[a, b]

@[category API, AMS 52, simp] theorem pt_apply_zero (a b : ℝ) : pt a b 0 = a := rfl
@[category API, AMS 52, simp] theorem pt_apply_one (a b : ℝ) : pt a b 1 = b := rfl

/-- Squared distances in the plane, in coordinates. -/
@[category API, AMS 52]
theorem dist_sq_eq_coords (x y : ℝ²) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Membership in the closed unit disk, in coordinates. -/
@[category API, AMS 52]
theorem mem_unitDisk_iff (x : ℝ²) : x ∈ unitDisk ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  rw [unitDisk, Metric.mem_closedBall, dist_zero_right]
  have h : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq_abs]
  constructor
  · intro hx; nlinarith [norm_nonneg x]
  · intro hx; nlinarith [norm_nonneg x]

/-- The set of admissible radii is bounded below. -/
@[category API, AMS 52]
theorem bddBelow_radii (n : ℕ) :
    BddBelow {r : ℝ | 0 ≤ r ∧ ∃ c : Fin n → ℝ², CoversWith n r c} :=
  ⟨0, fun _ hr => hr.1⟩

/-- An explicit covering by `n` disks of radius `r` gives an upper bound on `r(n)`. -/
@[category API, AMS 52]
theorem diskCoveringRadius_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {c : Fin n → ℝ²}
    (hc : CoversWith n r c) : diskCoveringRadius n ≤ r :=
  csInf_le (bddBelow_radii n) ⟨hr, c, hc⟩

/-! ### One disk -/

/-- A single disk of radius `r < 1` centred at `c` misses one of the two points `(1, 0)` and
`(-1, 0)`. -/
@[category API, AMS 52]
theorem one_disk_misses {r : ℝ} (hr : r < 1) (c : ℝ²) :
    ¬ unitDisk ⊆ Metric.closedBall c r := by
  intro h
  have hp : pt 1 0 ∈ unitDisk := by rw [mem_unitDisk_iff]; simp
  have hm : pt (-1) 0 ∈ unitDisk := by rw [mem_unitDisk_iff]; simp
  have h1 := h hp
  have h2 := h hm
  rw [Metric.mem_closedBall] at h1 h2
  have h3 : dist (pt 1 0) (pt (-1) 0) ≤ 2 * r := by
    calc dist (pt 1 0) (pt (-1) 0) ≤ dist (pt 1 0) c + dist c (pt (-1) 0) := dist_triangle _ _ _
      _ = dist (pt 1 0) c + dist (pt (-1) 0) c := by rw [dist_comm c]
      _ ≤ 2 * r := by linarith
  have h4 : dist (pt 1 0) (pt (-1) 0) ^ 2 = 4 := by rw [dist_sq_eq_coords]; simp; norm_num
  have h5 : 0 ≤ dist (pt 1 0) (pt (-1) 0) := dist_nonneg
  by_cases hr0 : 0 ≤ r
  · nlinarith
  · push Not at hr0
    linarith

/-- One disk covers the unit disk exactly when its radius is at least $1$, so $r(1) = 1$. -/
@[category test, AMS 52]
theorem diskCoveringRadius_one : diskCoveringRadius 1 = 1 := by
  apply le_antisymm
  · apply diskCoveringRadius_le zero_le_one (c := fun _ => 0)
    intro x hx
    simp only [Set.mem_iUnion]
    exact ⟨0, hx⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨r, ⟨hr0, c, hc⟩, hr1⟩ := exists_lt_of_csInf_lt
      (s := {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 1 → ℝ², CoversWith 1 r c})
      ⟨1, zero_le_one, fun _ => 0, fun x hx => by simp only [Set.mem_iUnion]; exact ⟨0, hx⟩⟩ hlt
    apply one_disk_misses hr1 (c 0)
    intro x hx
    have := hc hx
    simpa using this



/-! ### Two disks -/

/-- If a point of the plane is a convex combination of points of a closed ball, and the ball
has radius `r`, then ... (used below in weighted form). -/
@[category API, AMS 52]
theorem norm_combo_bound {ι : Type*} [Fintype ι] (z : ι → ℝ²) (w : ι → ℝ) (q : ℝ²) {r : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hsum : ∑ i, w i • z i = 0)
    (hz : ∀ i, ‖z i‖ = 1) (hq : ∀ i, dist (z i) q ≤ r) : 1 ≤ r ^ 2 := by
  have key : ∀ i, 1 + ‖q‖ ^ 2 - r ^ 2 ≤ 2 * inner ℝ (z i) q := by
    intro i
    have h := hq i
    have h2 : dist (z i) q ^ 2 ≤ r ^ 2 := by
      have hr : 0 ≤ r := le_trans dist_nonneg h
      exact pow_le_pow_left₀ dist_nonneg h 2
    rw [dist_eq_norm, norm_sub_sq_real, hz i] at h2
    linarith
  have hinner : ∑ i, w i * inner ℝ (z i) q = 0 := by
    have : inner ℝ (∑ i, w i • z i) q = 0 := by rw [hsum]; simp
    rw [sum_inner] at this
    simpa [real_inner_smul_left] using this
  have hle : ∑ i, w i * (1 + ‖q‖ ^ 2 - r ^ 2) ≤ ∑ i, w i * (2 * inner ℝ (z i) q) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (key i) (hw0 i)
  rw [← Finset.sum_mul, hw1, one_mul] at hle
  have hrhs : ∑ i, w i * (2 * inner ℝ (z i) q) = 0 := by
    rw [show (fun i => w i * (2 * inner ℝ (z i) q)) = fun i => 2 * (w i * inner ℝ (z i) q) from
      funext fun i => by ring]
    rw [← Finset.mul_sum, hinner, mul_zero]
  rw [hrhs] at hle
  nlinarith [sq_nonneg ‖q‖]


/-- The part of the unit circle covered by the closed ball of radius `r` around `c`. -/
@[category API, AMS 52]
def coveredArc (c : ℝ²) (r : ℝ) : Set ℝ² := {x | ‖x‖ = 1 ∧ x ∈ Metric.closedBall c r}

/-- If `r < 1`, the origin is not in the convex hull of the part of the unit circle covered by a
disk of radius `r`. -/
@[category API, AMS 52]
theorem zero_notMem_convexHull_coveredArc {r : ℝ} (hr : r < 1) (c : ℝ²) :
    (0 : ℝ²) ∉ convexHull ℝ (coveredArc c r) := by
  intro h0
  obtain ⟨ι, hι, z, w, hzs, -, hwpos, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have h := norm_combo_bound z w c (fun i => (hwpos i).le) hw1 hsum
    (fun i => (hzs ⟨i, rfl⟩).1) (fun i => (hzs ⟨i, rfl⟩).2)
  -- `h : 1 ≤ r ^ 2`, impossible for `r < 1` unless `r ≤ -1`, but then the ball is empty.
  by_cases hne : IsEmpty ι
  · have : ∑ i, w i = 0 := by simp
    linarith
  · rw [not_isEmpty_iff] at hne
    obtain ⟨i⟩ := hne
    have hr0 : 0 ≤ r := le_trans dist_nonneg (hzs ⟨i, rfl⟩).2
    nlinarith


/-- Every point of the convex hull of a set in the plane is a convex combination of three points
of the set (with zero weights allowed). -/
@[category API, AMS 52]
theorem exists_three_of_mem_convexHull {s : Set ℝ²} {x : ℝ²} (hx : x ∈ convexHull ℝ s)
    (hs : s.Nonempty) : ∃ (z : Fin 3 → ℝ²) (w : Fin 3 → ℝ), (∀ i, z i ∈ s) ∧ (∀ i, 0 ≤ w i) ∧
      ∑ i, w i = 1 ∧ ∑ i, w i • z i = x := by
  classical
  have hx' := hx
  rw [convexHull_eq_union] at hx'
  simp only [Set.mem_iUnion, exists_prop] at hx'
  obtain ⟨t, hts, hind, hxt⟩ := hx'
  rw [Finset.convexHull_eq] at hxt
  obtain ⟨w, hw0, hw1, hwx⟩ := hxt
  have hcard : t.card ≤ 3 := by
    have h1 := hind.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → ℝ²))) ≤ 2 :=
      (Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin)
    rw [Fintype.card_coe] at h1
    omega
  -- enumerate `t` by a surjection from `Fin 3`
  obtain ⟨p, hp⟩ := hs
  have ht : ∃ g : Fin 3 → ℝ², (∀ i, g i ∈ s) ∧ ∀ y ∈ t, ∃ i, g i = y := by
    rcases Finset.eq_empty_or_nonempty t with rfl | hne
    · refine ⟨fun _ => p, fun _ => hp, fun y hy => ?_⟩
      simp at hy
    · have hpos : 0 < t.card := Finset.card_pos.mpr hne
      let e := t.equivFin
      refine ⟨fun i => if h : (i : ℕ) < t.card then ((e.symm ⟨i, h⟩ : t) : ℝ²) else p, ?_, ?_⟩
      · intro i
        dsimp only
        split_ifs
        · exact hts (e.symm _).2
        · exact hp
      · intro y hy
        refine ⟨⟨(e ⟨y, hy⟩ : Fin t.card), lt_of_lt_of_le (e ⟨y, hy⟩).2 hcard⟩, ?_⟩
        simp
  obtain ⟨g, hgs, hsurj⟩ := ht
  -- push weights forward
  choose idx hidx using fun y : t => hsurj y y.2
  refine ⟨g, fun i => ∑ y : t, if idx y = i then w y else 0, hgs, ?_, ?_, ?_⟩
  · intro i
    exact Finset.sum_nonneg fun y _ => by split_ifs <;> simp [hw0 y y.2]
  · rw [Finset.sum_comm]
    have : ∀ y : t, ∑ i, (if idx y = i then w y else 0) = w y := by
      intro y; simp
    simp_rw [this]
    rw [Finset.sum_coe_sort t w]
    exact hw1
  · have : ∀ i, (∑ y : t, if idx y = i then w y else 0) • g i =
        ∑ y : t, (if idx y = i then w y else 0) • g i := by
      intro i; rw [Finset.sum_smul]
    simp_rw [this]
    rw [Finset.sum_comm]
    have hy : ∀ y : t, ∑ i, (if idx y = i then w y else 0) • g i = w y • (y : ℝ²) := by
      intro y
      simp [hidx y]
    simp_rw [hy]
    rw [Finset.sum_coe_sort t (fun y => w y • y)]
    rw [← hwx, Finset.centerMass_eq_of_sum_1 _ _ hw1]
    simp


/-- The convex hull of a compact set in the plane is compact. -/
@[category API, AMS 52]
theorem isCompact_convexHull_plane {s : Set ℝ²} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  -- convex hull = image of the compact set `s³ × stdSimplex` under the combination map
  let K : Set ((Fin 3 → ℝ²) × (Fin 3 → ℝ)) :=
    {zw | (∀ i, zw.1 i ∈ s) ∧ (∀ i, 0 ≤ zw.2 i) ∧ ∑ i, zw.2 i = 1}
  have hK : IsCompact K := by
    have h1 : IsCompact {z : Fin 3 → ℝ² | ∀ i, z i ∈ s} := by
      rw [show {z : Fin 3 → ℝ² | ∀ i, z i ∈ s} = Set.pi Set.univ (fun _ => s) by
        ext z; simp [Set.mem_pi]]
      exact isCompact_univ_pi fun _ => hs
    have h2 : IsCompact {w : Fin 3 → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
      have hc : IsClosed {w : Fin 3 → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
        have : {w : Fin 3 → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} =
            (⋂ i, {w : Fin 3 → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
          ext w; simp
        rw [this]
        exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
      refine (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
        hc ?_
      rintro w ⟨hw0, hw1⟩
      rw [Set.mem_univ_pi]
      intro i
      refine ⟨hw0 i, ?_⟩
      rw [← hw1]
      exact Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
    exact h1.prod h2
  have hcont : Continuous fun zw : (Fin 3 → ℝ²) × (Fin 3 → ℝ) => ∑ i, zw.2 i • zw.1 i := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp continuous_snd).smul ((continuous_apply i).comp continuous_fst)
  have himage : (fun zw : (Fin 3 → ℝ²) × (Fin 3 → ℝ) => ∑ i, zw.2 i • zw.1 i) '' K =
      convexHull ℝ s := by
    apply Set.Subset.antisymm
    · rintro x ⟨zw, hzw, rfl⟩
      apply (convex_convexHull ℝ s).sum_mem
      · intro i _; exact hzw.2.1 i
      · exact hzw.2.2
      · intro i _; exact subset_convexHull ℝ s (hzw.1 i)
    · intro x hx
      obtain ⟨z, w, hzs, hw0, hw1, hsum⟩ := exists_three_of_mem_convexHull hx hne
      exact ⟨(z, w), ⟨hzs, hw0, hw1⟩, hsum⟩
  rw [← himage]
  exact hK.image hcont

/-- The covered arc is compact. -/
@[category API, AMS 52]
theorem isCompact_coveredArc (c : ℝ²) (r : ℝ) : IsCompact (coveredArc c r) := by
  have h : coveredArc c r = Metric.sphere (0 : ℝ²) 1 ∩ Metric.closedBall c r := by
    ext x; simp [coveredArc]
  rw [h]
  exact (isCompact_sphere _ _).inter_right Metric.isClosed_closedBall

/-- A nonzero continuous linear functional on the plane takes a nonpositive value somewhere on
the unit circle. -/
@[category API, AMS 52]
theorem exists_unit_nonpos (f : StrongDual ℝ ℝ²) (hf : f ≠ 0) :
    ∃ x : ℝ², ‖x‖ = 1 ∧ f x ≤ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (ContinuousLinearMap.ext h)
  set u := if 0 < f v then -v else v
  have hu : f u < 0 := by
    by_cases h : 0 < f v
    · simp [u, h, map_neg]
    · simp [u, h]
      exact lt_of_le_of_ne (not_lt.mp h) hv
  have hun : u ≠ 0 := by
    intro h; rw [h] at hu; simp at hu
  refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hun)]
  · rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hu.le

/-- If `r < 1`, there is a point of the unit circle not covered by the disk of radius `r` around
`c`, and the uncovered points include a point in the closed half-plane `{x | f x ≤ 0}` for some
separating functional `f`. More precisely, there is a nonzero `f` with `f x > 0` for all `x` in
the covered arc. -/
@[category API, AMS 52]
theorem exists_separating_functional {r : ℝ} (hr : r < 1) (c : ℝ²) :
    ∃ f : StrongDual ℝ ℝ², f ≠ 0 ∧ ∀ x ∈ coveredArc c r, 0 < f x := by
  by_cases hemp : coveredArc c r = ∅
  · refine ⟨innerSL ℝ (pt 1 0), ?_, ?_⟩
    · intro h
      have := congrArg (fun g : StrongDual ℝ ℝ² => g (pt 1 0)) h
      simp [innerSL_apply_apply, pt] at this
    · intro x hx; rw [hemp] at hx; exact absurd hx (Set.notMem_empty x)
  · have hclosed : IsClosed (convexHull ℝ (coveredArc c r)) :=
      (isCompact_convexHull_plane (isCompact_coveredArc c r)).isClosed
    obtain ⟨f, u, hfu, hlt⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      hclosed (zero_notMem_convexHull_coveredArc hr c)
    have h0 : f 0 = 0 := map_zero f
    rw [h0] at hfu
    obtain ⟨x0, hx0⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    refine ⟨f, ?_, fun x hx => hfu.trans (hlt x (subset_convexHull ℝ _ hx))⟩
    intro hf
    have := hlt x0 (subset_convexHull ℝ _ hx0)
    rw [hf] at this
    simp at this
    linarith


/-- The vector representing a continuous linear functional on the plane. -/
@[category API, AMS 52]
noncomputable def reprVec (f : StrongDual ℝ ℝ²) : ℝ² := (InnerProductSpace.toDual ℝ ℝ²).symm f

@[category API, AMS 52]
theorem inner_reprVec (f : StrongDual ℝ ℝ²) (x : ℝ²) : inner ℝ (reprVec f) x = f x :=
  InnerProductSpace.toDual_symm_apply

@[category API, AMS 52]
theorem reprVec_ne_zero {f : StrongDual ℝ ℝ²} (hf : f ≠ 0) : reprVec f ≠ 0 := by
  intro h
  apply hf
  ext x
  rw [← inner_reprVec, h]
  simp

/-- Two closed half-planes through the origin have a common point on the unit circle. -/
@[category API, AMS 52]
theorem exists_common_nonpos (f g : StrongDual ℝ ℝ²) (hf : f ≠ 0) :
    ∃ x : ℝ², ‖x‖ = 1 ∧ f x ≤ 0 ∧ g x ≤ 0 := by
  set a := reprVec f
  set b := reprVec g
  have ha : a ≠ 0 := reprVec_ne_zero hf
  -- a vector orthogonal to `a`, rotated by 90 degrees
  set aperp : ℝ² := pt (-(a 1)) (a 0)
  have hperp : inner ℝ a aperp = 0 := by
    rw [PiLp.inner_apply]
    simp [aperp, pt]; ring
  have hperpnorm : ‖aperp‖ = ‖a‖ := by
    have h1 : ‖aperp‖ ^ 2 = ‖a‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, aperp, pt, sq_abs]
      ring
    nlinarith [norm_nonneg aperp, norm_nonneg a]
  have haperp : aperp ≠ 0 := by rw [← norm_ne_zero_iff, hperpnorm]; exact norm_ne_zero_iff.mpr ha
  -- choose the sign so that `g` is nonpositive
  set w := if g aperp ≤ 0 then aperp else -aperp
  have hwperp : inner ℝ a w = 0 := by
    by_cases h : g aperp ≤ 0
    · simp [w, h, hperp]
    · simp [w, h, inner_neg_right, hperp]
  have hwne : w ≠ 0 := by
    by_cases h : g aperp ≤ 0
    · simp [w, h, haperp]
    · simp [w, h, haperp]
  have hgw : g w ≤ 0 := by
    by_cases h : g aperp ≤ 0
    · simp [w, h]
    · simp only [w, h, ↓reduceIte, map_neg]
      linarith [not_le.mp h]
  refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwne)]
  · rw [← inner_reprVec, inner_smul_right, hwperp, mul_zero]
  · rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hgw

/-- Two disks of radius less than $1$ cannot cover the unit circle, hence cannot cover the unit
disk. -/
@[category API, AMS 52]
theorem two_disks_miss {r : ℝ} (hr : r < 1) (c : Fin 2 → ℝ²) : ¬ CoversWith 2 r c := by
  intro hcov
  obtain ⟨f, hf, hfp⟩ := exists_separating_functional hr (c 0)
  obtain ⟨g, hg, hgp⟩ := exists_separating_functional hr (c 1)
  obtain ⟨x, hx1, hxf, hxg⟩ := exists_common_nonpos f g hf
  have hxU : x ∈ unitDisk := by
    rw [unitDisk, Metric.mem_closedBall, dist_zero_right, hx1]
  have hmem := hcov hxU
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨i, hi⟩ := hmem
  have hxa : x ∈ coveredArc (c i) r := ⟨hx1, hi⟩
  fin_cases i
  · exact absurd (hfp x hxa) (not_lt.mpr hxf)
  · exact absurd (hgp x hxa) (not_lt.mpr hxg)

/-- Two disks of radius $1$ centred at the origin cover the unit disk, and no smaller radius
works, so $r(2) = 1$. -/
@[category test, AMS 52]
theorem diskCoveringRadius_two : diskCoveringRadius 2 = 1 := by
  have hcover : CoversWith 2 1 (fun _ => 0) := by
    intro x hx
    simp only [Set.mem_iUnion]
    exact ⟨0, hx⟩
  apply le_antisymm
  · exact diskCoveringRadius_le zero_le_one hcover
  · by_contra hlt
    push Not at hlt
    obtain ⟨r, ⟨hr0, c, hc⟩, hr1⟩ := exists_lt_of_csInf_lt
      (s := {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 2 → ℝ², CoversWith 2 r c})
      ⟨1, zero_le_one, _, hcover⟩ hlt
    exact two_disks_miss hr1 c hc


/-- For every `n ≥ 1`, `n` disks of radius $1$ centred at the origin cover the unit disk, so
`r(n) ≤ 1`. -/
@[category test, AMS 52]
theorem diskCoveringRadius_le_one {n : ℕ} (hn : 1 ≤ n) : diskCoveringRadius n ≤ 1 := by
  apply diskCoveringRadius_le zero_le_one (c := fun _ => 0)
  intro x hx
  simp only [Set.mem_iUnion]
  exact ⟨⟨0, hn⟩, hx⟩

end DiskCoveringProblem
