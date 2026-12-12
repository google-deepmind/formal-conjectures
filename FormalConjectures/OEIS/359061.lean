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
# $k$-gons formed by compass circles on the vertices of a regular $n$-gon

$T(n,k)$ ($n \ge 2$, $k \ge 2$) is the number of $k$-gons among all circles that can be drawn
on the vertices of a regular $n$-gon with a compass. As in A331702, each ordered pair of distinct
vertices gives the circle centred at the first vertex through the second.

A $k$-gon is a bounded connected component of the complement of the union of the circles whose
frontier contains exactly $k$ edges. The vertices of the arrangement are the points on at least
two distinct circles, and the edges are the connected components of a circle minus these
vertices. Only bounded regions are counted, as in A359046.

*References:*
- [A359061](https://oeis.org/A359061)
- [A331702](https://oeis.org/A331702)
- [A359046](https://oeis.org/A359046)
-/

@[expose] public section

namespace OeisA359061

/-- The `k`-th vertex of a regular `n`-gon on the unit circle. -/
noncomputable def vertex (n k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / n)

/-- The vertex set of a regular `n`-gon. -/
def vertices (n : ℕ) : Set ℂ :=
  {z | ∃ k < n, z = vertex n k}

/-- The circles centred at one vertex and passing through another vertex. -/
def circles (n : ℕ) : Set (Set ℂ) :=
  {C | ∃ c ∈ vertices n, ∃ p ∈ vertices n, c ≠ p ∧ C = Metric.sphere c (dist c p)}

/-- The union of all circles. -/
def figure (n : ℕ) : Set ℂ :=
  ⋃ C ∈ circles n, C

/-- The vertices of the arrangement: the points on at least two distinct circles. -/
def arrVertices (n : ℕ) : Set ℂ :=
  {z | ∃ C₁ ∈ circles n, ∃ C₂ ∈ circles n, C₁ ≠ C₂ ∧ z ∈ C₁ ∧ z ∈ C₂}

/-- An edge of the arrangement: a connected component of a circle minus the vertices of the
arrangement. -/
def IsEdge (n : ℕ) (e : Set ℂ) : Prop :=
  ∃ C ∈ circles n, ∃ z ∈ C \ arrVertices n, e = connectedComponentIn (C \ arrVertices n) z

/-- A region of the arrangement: a connected component of the complement of the figure. -/
def IsRegion (n : ℕ) (R : Set ℂ) : Prop :=
  ∃ z ∉ figure n, R = connectedComponentIn (figure n)ᶜ z

/-- The edges on the frontier of a region. -/
def sides (n : ℕ) (R : Set ℂ) : Set (Set ℂ) :=
  {e | IsEdge n e ∧ e ⊆ frontier R}

/-- `R` is a bounded region with exactly `k` edges. -/
def IsBoundedKGon (n k : ℕ) (R : Set ℂ) : Prop :=
  IsRegion n R ∧ Bornology.IsBounded R ∧ (sides n R).encard = k

section TwoTwo

/-! ### The term $T(2,2) = 3$

For $n = 2$ the arrangement consists of the two circles of radius $2$ centred at $\pm 1$. They
meet at $\pm i\sqrt 3$ and cut the plane into a lens, two lunes and the outer region. -/

open Metric

@[category API, AMS 51]
private lemma norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

@[category API, AMS 51]
private lemma dist_lt_two {z c : ℂ} :
    dist z c < 2 ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 < 4 := by
  rw [Complex.dist_eq, ← sq_lt_sq₀ (norm_nonneg _) zero_le_two, norm_sq_eq]; norm_num

@[category API, AMS 51]
private lemma dist_le_two {z c : ℂ} :
    dist z c ≤ 2 ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 ≤ 4 := by
  rw [Complex.dist_eq, ← sq_le_sq₀ (norm_nonneg _) zero_le_two, norm_sq_eq]; norm_num

@[category API, AMS 51]
private lemma dist_eq_two {z c : ℂ} :
    dist z c = 2 ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 = 4 := by
  rw [Complex.dist_eq, ← sq_eq_sq₀ (norm_nonneg _) zero_le_two, norm_sq_eq]; norm_num

@[category API, AMS 51]
private lemma norm_eq_two {u : ℂ} : ‖u‖ = 2 ↔ u.re ^ 2 + u.im ^ 2 = 4 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_two, norm_sq_eq]; norm_num

/-- Rewrites membership in discs and circles of radius `2` into coordinates. -/
local macro "coords" : tactic => `(tactic| simp only [mem_ball, mem_closedBall, mem_sphere,
  dist_lt_two, dist_le_two, dist_eq_two, norm_eq_two, Set.mem_inter_iff, Set.mem_sdiff,
  Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Complex.one_re, Complex.one_im,
  Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im, Complex.re_ofNat,
  Complex.im_ofNat, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
  Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.real_smul, Complex.mul_re,
  Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, not_le, not_lt] at *)

@[category API, AMS 51]
private lemma vertex_two_one : vertex 2 1 = -1 := by
  rw [vertex, show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
    Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

@[category API, AMS 51]
private lemma vertices_two : vertices 2 = {1, -1} := by
  ext z
  simp only [vertices, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k
    · simp [vertex]
    · exact .inr vertex_two_one
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, by simp [vertex]⟩
    · exact ⟨1, by norm_num, vertex_two_one.symm⟩

@[category API, AMS 51]
private lemma circles_two : circles 2 = {sphere 1 2, sphere (-1) 2} := by
  ext C
  simp only [circles, vertices_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, hc, p, hp, hcp, rfl⟩
    rcases hc with rfl | rfl <;> rcases hp with rfl | rfl <;>
      first | exact absurd rfl hcp | norm_num [Complex.dist_eq]
  · rintro (rfl | rfl)
    · exact ⟨1, .inl rfl, -1, .inr rfl, by norm_num, by norm_num [Complex.dist_eq]⟩
    · exact ⟨-1, .inr rfl, 1, .inl rfl, by norm_num, by norm_num [Complex.dist_eq]⟩

@[category API, AMS 51]
private lemma figure_two : figure 2 = sphere 1 2 ∪ sphere (-1) 2 := by
  simp [figure, circles_two]

@[category API, AMS 51]
private lemma arrVertices_two : arrVertices 2 = sphere 1 2 ∩ sphere (-1) 2 := by
  have hne : sphere (1 : ℂ) 2 ≠ sphere (-1) 2 := fun h => by
    have h3 : (3 : ℂ) ∈ sphere (1 : ℂ) 2 := by coords; norm_num
    rw [h] at h3; coords; norm_num at h3
  ext z
  simp only [arrVertices, circles_two, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨C₁, h₁, C₂, h₂, h, hz₁, hz₂⟩
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      first | exact absurd rfl h | exact ⟨hz₁, hz₂⟩ | exact ⟨hz₂, hz₁⟩
  · rintro ⟨ha, hb⟩
    exact ⟨_, .inl rfl, _, .inr rfl, hne, ha, hb⟩

/-- A connected component of `S` is the piece `T = S ∩ P` of a separation `S ⊆ P ∪ Q` by
disjoint open sets, as soon as that piece is preconnected. -/
@[category API, AMS 51]
private lemma connectedComponentIn_eq {S P Q T : Set ℂ} (hP : IsOpen P) (hQ : IsOpen Q)
    (hPQ : Disjoint P Q) (hS : S ⊆ P ∪ Q) (hT : S ∩ P = T) (hc : IsPreconnected T) {z : ℂ}
    (hzS : z ∈ S) (hzP : z ∈ P) : connectedComponentIn S z = T := by
  subst hT
  refine subset_antisymm (fun w hw => ⟨connectedComponentIn_subset _ _ hw, ?_⟩)
    (hc.subset_connectedComponentIn ⟨hzS, hzP⟩ Set.inter_subset_left)
  exact IsPreconnected.subset_left_of_subset_union hP hQ hPQ
    ((connectedComponentIn_subset _ _).trans hS) ⟨z, mem_connectedComponentIn hzS, hzP⟩
    isPreconnected_connectedComponentIn hw

/-! The three bounded regions. -/

private def lens : Set ℂ := ball 1 2 ∩ ball (-1) 2

private def lune₁ : Set ℂ := ball 1 2 ∩ (closedBall (-1) 2)ᶜ

private def lune₂ : Set ℂ := ball (-1) 2 ∩ (closedBall 1 2)ᶜ

/-- The lune `lune₁` is preconnected: every point is joined to `2` by two segments, the first
one towards the tip `3` of the lune. -/
@[category API, AMS 51]
private lemma isPreconnected_lune₁ : IsPreconnected lune₁ := by
  refine isPreconnected_of_forall 2 fun y hy => ?_
  have h2 : (2 : ℂ) ∈ ball 1 2 := by coords; norm_num
  have hw : y / 4 + 9 / 4 ∈ ball (1 : ℂ) 2 := by
    simp only [lune₁] at hy; coords; nlinarith
  refine ⟨segment ℝ y (y / 4 + 9 / 4) ∪ segment ℝ (y / 4 + 9 / 4) 2, ?_,
    .inr (right_mem_segment _ _ _), .inl (left_mem_segment _ _ _),
    (convex_segment _ _).isPreconnected.union _ (right_mem_segment _ _ _)
      (left_mem_segment _ _ _) (convex_segment _ _).isPreconnected⟩
  rintro v (hv | hv)
  · refine ⟨(convex_ball _ _).segment_subset hy.1 hw hv, ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
    simp only [lune₁] at hy; coords
    obtain rfl : a = 1 - b := by linarith
    nlinarith [mul_nonneg hb ha, mul_nonneg (mul_nonneg hb hb) ha]
  · refine ⟨(convex_ball _ _).segment_subset hw h2 hv, ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
    simp only [lune₁] at hy; coords
    obtain rfl : a = 1 - b := by linarith
    have hx : 0 ≤ y.re + 1 := by nlinarith [sq_nonneg y.im]
    nlinarith [mul_nonneg ha hx]

@[category API, AMS 51]
private lemma isPreconnected_lune₂ : IsPreconnected lune₂ := by
  convert isPreconnected_lune₁.image (fun z => -z) (by fun_prop : Continuous _).continuousOn
    using 1
  ext z
  refine ⟨fun hz => ⟨-z, ?_, neg_neg z⟩, ?_⟩
  · simp only [lune₁, lune₂] at *; coords; constructor <;> nlinarith
  · rintro ⟨w, hw, rfl⟩
    simp only [lune₁, lune₂] at *; coords; constructor <;> nlinarith

/-! The four edges. -/

private def aIn : Set ℂ := (sphere 1 2 \ sphere (-1) 2) ∩ {z | z.re < 0}

private def aOut : Set ℂ := (sphere 1 2 \ sphere (-1) 2) ∩ {z | 0 < z.re}

private def bIn : Set ℂ := (sphere (-1) 2 \ sphere 1 2) ∩ {z | 0 < z.re}

private def bOut : Set ℂ := (sphere (-1) 2 \ sphere 1 2) ∩ {z | z.re < 0}

/-- An arc `{u : ‖u‖ = 2, a < re u}` of the circle of radius `2` is preconnected. -/
@[category API, AMS 51]
private lemma isPreconnected_arc {a : ℝ} (h₁ : -2 ≤ a) (h₂ : a ≤ 2) :
    IsPreconnected {u : ℂ | ‖u‖ = 2 ∧ a < u.re} := by
  set β := Real.arccos (a / 2)
  have hcos : 2 * Real.cos β = a := by rw [Real.cos_arccos] <;> linarith
  have hπ : β ≤ Real.pi := Real.arccos_le_pi _
  convert (isPreconnected_Ioo (a := -β) (b := β)).image
    (fun θ : ℝ => 2 * Complex.exp (θ * Complex.I)) (by fun_prop : Continuous _).continuousOn
    using 1
  ext u
  constructor
  · rintro ⟨hn, hr⟩
    have hu : u ≠ 0 := by rintro rfl; simp at hn
    have hc : Real.cos β < Real.cos u.arg := by rw [Complex.cos_arg hu, hn]; linarith
    have hlt : |u.arg| < β := by
      by_contra h
      have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Complex.abs_arg_le_pi u)
        (not_lt.1 h)
      rw [Real.cos_abs] at this; linarith
    refine ⟨u.arg, abs_lt.1 hlt, ?_⟩
    simpa [hn] using Complex.norm_mul_exp_arg_mul_I u
  · rintro ⟨θ, hθ, rfl⟩
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) hπ (abs_lt.2 hθ)
    rw [Real.cos_abs] at this
    refine ⟨by simp [Complex.norm_exp_ofReal_mul_I], ?_⟩
    simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.re_ofNat, Complex.im_ofNat]
    linarith

@[category API, AMS 51]
private lemma isPreconnected_aIn : IsPreconnected aIn := by
  convert (isPreconnected_arc (a := 1) (by norm_num) (by norm_num)).image (fun u => 1 - u)
    (by fun_prop : Continuous _).continuousOn using 1
  ext z
  refine ⟨fun hz => ⟨1 - z, ?_, by ring⟩, ?_⟩
  · simp only [aIn] at hz; coords; constructor <;> nlinarith
  · rintro ⟨u, hu, rfl⟩
    simp only [aIn]; coords
    exact ⟨⟨by nlinarith, fun h => by nlinarith⟩, by linarith⟩

@[category API, AMS 51]
private lemma isPreconnected_aOut : IsPreconnected aOut := by
  convert (isPreconnected_arc (a := -1) (by norm_num) (by norm_num)).image (fun u => 1 + u)
    (by fun_prop : Continuous _).continuousOn using 1
  ext z
  refine ⟨fun hz => ⟨z - 1, ?_, by ring⟩, ?_⟩
  · simp only [aOut] at hz; coords; constructor <;> nlinarith
  · rintro ⟨u, hu, rfl⟩
    simp only [aOut]; coords
    exact ⟨⟨by nlinarith, fun h => by nlinarith⟩, by linarith⟩

@[category API, AMS 51]
private lemma isPreconnected_bIn : IsPreconnected bIn := by
  convert (isPreconnected_arc (a := 1) (by norm_num) (by norm_num)).image (fun u => -1 + u)
    (by fun_prop : Continuous _).continuousOn using 1
  ext z
  refine ⟨fun hz => ⟨z + 1, ?_, by ring⟩, ?_⟩
  · simp only [bIn] at hz; coords; constructor <;> nlinarith
  · rintro ⟨u, hu, rfl⟩
    simp only [bIn]; coords
    exact ⟨⟨by nlinarith, fun h => by nlinarith⟩, by linarith⟩

@[category API, AMS 51]
private lemma isPreconnected_bOut : IsPreconnected bOut := by
  convert (isPreconnected_arc (a := -1) (by norm_num) (by norm_num)).image (fun u => -1 - u)
    (by fun_prop : Continuous _).continuousOn using 1
  ext z
  refine ⟨fun hz => ⟨-1 - z, ?_, by ring⟩, ?_⟩
  · simp only [bOut] at hz; coords; constructor <;> nlinarith
  · rintro ⟨u, hu, rfl⟩
    simp only [bOut]; coords
    exact ⟨⟨by nlinarith, fun h => by nlinarith⟩, by linarith⟩

@[category API, AMS 51]
private lemma isEdge_two {e : Set ℂ} :
    IsEdge 2 e ↔ e = aIn ∨ e = aOut ∨ e = bIn ∨ e = bOut := by
  have hP : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  have hQ : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hPQ : Disjoint {z : ℂ | z.re < 0} {z : ℂ | 0 < z.re} :=
    Set.disjoint_left.2 fun z (h₁ : z.re < 0) (h₂ : 0 < z.re) => lt_asymm h₁ h₂
  have hA : sphere 1 2 \ sphere (-1) 2 ⊆ {z : ℂ | z.re < 0} ∪ {z | 0 < z.re} := by
    intro z hz; coords
    rcases lt_trichotomy z.re 0 with h | h | h
    · exact .inl h
    · exact absurd (by nlinarith) hz.2
    · exact .inr h
  have hB : sphere (-1) 2 \ sphere 1 2 ⊆ {z : ℂ | z.re < 0} ∪ {z | 0 < z.re} := by
    intro z hz; coords
    rcases lt_trichotomy z.re 0 with h | h | h
    · exact .inl h
    · exact absurd (by nlinarith) hz.2
    · exact .inr h
  have hQP := hPQ.symm
  rw [Set.union_comm] at hA hB
  simp only [IsEdge, circles_two, arrVertices_two, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, Set.sdiff_self_inter, Set.sdiff_inter_self_eq_sdiff]
  constructor
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · rcases hA hz with h | h
      · exact .inr (.inl (connectedComponentIn_eq hQ hP hQP hA rfl isPreconnected_aOut hz h))
      · rw [Set.union_comm] at hA
        exact .inl (connectedComponentIn_eq hP hQ hPQ hA rfl isPreconnected_aIn hz h)
    · rcases hB hz with h | h
      · exact .inr (.inr (.inl (connectedComponentIn_eq hQ hP hQP hB rfl isPreconnected_bIn hz h)))
      · rw [Set.union_comm] at hB
        exact .inr (.inr (.inr (connectedComponentIn_eq hP hQ hPQ hB rfl isPreconnected_bOut hz h)))
  · have h₁ : (-1 : ℂ) ∈ sphere 1 2 \ sphere (-1) 2 := by coords; norm_num
    have h₂ : (3 : ℂ) ∈ sphere 1 2 \ sphere (-1) 2 := by coords; norm_num
    have h₃ : (1 : ℂ) ∈ sphere (-1) 2 \ sphere 1 2 := by coords; norm_num
    have h₄ : (-3 : ℂ) ∈ sphere (-1) 2 \ sphere 1 2 := by coords; norm_num
    rintro (rfl | rfl | rfl | rfl)
    · rw [Set.union_comm] at hA
      exact .inl ⟨-1, h₁, (connectedComponentIn_eq hP hQ hPQ hA rfl isPreconnected_aIn h₁
        (by norm_num)).symm⟩
    · exact .inl ⟨3, h₂, (connectedComponentIn_eq hQ hP hQP hA rfl isPreconnected_aOut h₂
        (by norm_num)).symm⟩
    · exact .inr ⟨1, h₃, (connectedComponentIn_eq hQ hP hQP hB rfl isPreconnected_bIn h₃
        (by norm_num)).symm⟩
    · rw [Set.union_comm] at hB
      exact .inr ⟨-3, h₄, (connectedComponentIn_eq hP hQ hPQ hB rfl isPreconnected_bOut h₄
        (by norm_num)).symm⟩

/-! The edges on the frontier of each bounded region. -/

@[category API, AMS 51]
private lemma mem_frontier_inter {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) {w : ℂ}
    (hwU : w ∈ U) (hwV : w ∈ closure V) (hw : w ∉ V) : w ∈ frontier (U ∩ V) := by
  rw [(hU.inter hV).frontier_eq]
  exact ⟨hU.inter_closure ⟨hwU, hwV⟩, fun h => hw h.2⟩

@[category API, AMS 51]
private lemma not_subset_frontier {R W e : Set ℂ} (hW : IsOpen W) (hWR : Disjoint W R) {p : ℂ}
    (hpe : p ∈ e) (hpW : p ∈ W) : ¬ e ⊆ frontier R := fun h =>
  Set.disjoint_left.1 (hWR.closure_right hW) hpW (frontier_subset_closure (h hpe))

@[category API, AMS 51]
private lemma closure_ball_two (c : ℂ) : closure (ball c 2) = closedBall c 2 :=
  closure_ball c two_ne_zero

@[category API, AMS 51]
private lemma closure_compl_closedBall_two (c : ℂ) :
    closure (closedBall c 2)ᶜ = (ball c 2)ᶜ := by
  rw [closure_compl, interior_closedBall c two_ne_zero]

@[category API, AMS 51]
private lemma aIn_ne_bIn : aIn ≠ bIn := fun h => by
  have : (-1 : ℂ) ∈ aIn := by simp only [aIn]; coords; norm_num
  rw [h] at this; simp only [bIn] at this; coords; norm_num at this

@[category API, AMS 51]
private lemma aOut_ne_bIn : aOut ≠ bIn := fun h => by
  have : (3 : ℂ) ∈ aOut := by simp only [aOut]; coords; norm_num
  rw [h] at this; simp only [bIn] at this; coords; norm_num at this

@[category API, AMS 51]
private lemma bOut_ne_aIn : bOut ≠ aIn := fun h => by
  have : (-3 : ℂ) ∈ bOut := by simp only [bOut]; coords; norm_num
  rw [h] at this; simp only [aIn] at this; coords; norm_num at this

@[category API, AMS 51]
private lemma sides_lens : sides 2 lens = {aIn, bIn} := by
  ext e
  simp only [sides, Set.mem_ofPred_eq, isEdge_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨he | he | he | he, hsub⟩ <;> subst he
    · exact .inl rfl
    · refine absurd hsub (not_subset_frontier isClosed_closedBall.isOpen_compl
        (W := (closedBall (-1) 2)ᶜ) ?_ (p := 3) ?_ ?_) <;> (try simp only [lens, aOut]) <;>
        [exact Set.disjoint_left.2 fun z hz hz' => hz (ball_subset_closedBall hz'.2);
          (coords; norm_num); (coords; norm_num)]
    · exact .inr rfl
    · refine absurd hsub (not_subset_frontier isClosed_closedBall.isOpen_compl
        (W := (closedBall 1 2)ᶜ) ?_ (p := -3) ?_ ?_) <;> (try simp only [lens, bOut]) <;>
        [exact Set.disjoint_left.2 fun z hz hz' => hz (ball_subset_closedBall hz'.1);
          (coords; norm_num); (coords; norm_num)]
  · rintro (rfl | rfl)
    · refine ⟨.inl rfl, fun w hw => ?_⟩
      rw [lens, Set.inter_comm]
      simp only [aIn] at hw
      exact mem_frontier_inter isOpen_ball isOpen_ball (by coords; nlinarith)
        (by rw [closure_ball_two]; coords; linarith) (by coords; linarith)
    · refine ⟨.inr (.inr (.inl rfl)), fun w hw => ?_⟩
      simp only [bIn] at hw
      exact mem_frontier_inter isOpen_ball isOpen_ball (by coords; nlinarith)
        (by rw [closure_ball_two]; coords; linarith) (by coords; linarith)

@[category API, AMS 51]
private lemma sides_lune₁ : sides 2 lune₁ = {aOut, bIn} := by
  ext e
  simp only [sides, Set.mem_ofPred_eq, isEdge_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨he | he | he | he, hsub⟩ <;> subst he
    · refine absurd hsub (not_subset_frontier isOpen_ball
        (W := ball (-1) 2) ?_ (p := -1) ?_ ?_) <;> (try simp only [lune₁, aIn]) <;>
        [exact Set.disjoint_left.2 fun z hz hz' => hz'.2 (ball_subset_closedBall hz);
          (coords; norm_num); (coords; norm_num)]
    · exact .inl rfl
    · exact .inr rfl
    · refine absurd hsub (not_subset_frontier isClosed_closedBall.isOpen_compl
        (W := (closedBall 1 2)ᶜ) ?_ (p := -3) ?_ ?_) <;> (try simp only [lune₁, bOut]) <;>
        [exact Set.disjoint_left.2 fun z hz hz' => hz (ball_subset_closedBall hz'.1);
          (coords; norm_num); (coords; norm_num)]
  · rintro (rfl | rfl)
    · refine ⟨.inr (.inl rfl), fun w hw => ?_⟩
      rw [lune₁, Set.inter_comm]
      simp only [aOut] at hw
      exact mem_frontier_inter isClosed_closedBall.isOpen_compl isOpen_ball
        (by coords; nlinarith) (by rw [closure_ball_two]; coords; linarith) (by coords; linarith)
    · refine ⟨.inr (.inr (.inl rfl)), fun w hw => ?_⟩
      simp only [bIn] at hw
      exact mem_frontier_inter isOpen_ball isClosed_closedBall.isOpen_compl
        (by coords; nlinarith) (by rw [closure_compl_closedBall_two]; coords; linarith)
        (by coords; linarith)

@[category API, AMS 51]
private lemma sides_lune₂ : sides 2 lune₂ = {bOut, aIn} := by
  ext e
  simp only [sides, Set.mem_ofPred_eq, isEdge_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨he | he | he | he, hsub⟩ <;> subst he
    · exact .inr rfl
    · refine absurd hsub (not_subset_frontier isClosed_closedBall.isOpen_compl
        (W := (closedBall (-1) 2)ᶜ) ?_ (p := 3) ?_ ?_) <;> (try simp only [lune₂, aOut]) <;>
        [exact Set.disjoint_left.2 fun z hz hz' => hz (ball_subset_closedBall hz'.1);
          (coords; norm_num); (coords; norm_num)]
    · refine absurd hsub (not_subset_frontier isOpen_ball
        (W := ball 1 2) ?_ (p := 1) ?_ ?_) <;> (try simp only [lune₂, bIn]) <;>
        [exact Set.disjoint_left.2 fun z hz hz' => hz'.2 (ball_subset_closedBall hz);
          (coords; norm_num); (coords; norm_num)]
    · exact .inl rfl
  · rintro (rfl | rfl)
    · refine ⟨.inr (.inr (.inr rfl)), fun w hw => ?_⟩
      rw [lune₂, Set.inter_comm]
      simp only [bOut] at hw
      exact mem_frontier_inter isClosed_closedBall.isOpen_compl isOpen_ball
        (by coords; nlinarith) (by rw [closure_ball_two]; coords; linarith) (by coords; linarith)
    · refine ⟨.inl rfl, fun w hw => ?_⟩
      simp only [aIn] at hw
      exact mem_frontier_inter isOpen_ball isClosed_closedBall.isOpen_compl
        (by coords; nlinarith) (by rw [closure_compl_closedBall_two]; coords; linarith)
        (by coords; linarith)

/-! The regions of the arrangement. -/

/-- A point outside both closed discs lies in an unbounded region: it contains the ray from the
point away from the origin. -/
@[category API, AMS 51]
private lemma not_isBounded {z : ℂ} (h₁ : z ∉ closedBall 1 2)
    (h₂ : z ∉ closedBall (-1) 2) :
    ¬ Bornology.IsBounded (connectedComponentIn (sphere 1 2 ∪ sphere (-1) 2)ᶜ z) := by
  have hz : z ≠ 0 := by rintro rfl; coords; norm_num at h₁
  have hray : (fun t : ℝ => (t : ℂ) * z) '' Set.Ici 1 ⊆
      connectedComponentIn (sphere 1 2 ∪ sphere (-1) 2)ᶜ z := by
    refine (isPreconnected_Ici.image _ (by fun_prop : Continuous _).continuousOn
      ).subset_connectedComponentIn ⟨1, Set.mem_Ici.2 le_rfl, by simp⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_Ici] at ht
    coords
    have hpos : 0 ≤ (t + 1) * (z.re ^ 2 + z.im ^ 2) - 2 * z.re := by nlinarith
    have k₁ : (t * z.re - 1) ^ 2 + (t * z.im) ^ 2 - ((z.re - 1) ^ 2 + z.im ^ 2) =
      (t - 1) * ((t + 1) * (z.re ^ 2 + z.im ^ 2) - 2 * z.re) := by ring
    have k₂ : (t * z.re + 1) ^ 2 + (t * z.im) ^ 2 - ((z.re + 1) ^ 2 + z.im ^ 2) =
      (t - 1) * ((t + 1) * (z.re ^ 2 + z.im ^ 2) + 2 * z.re) := by ring
    have hpos' : 0 ≤ (t + 1) * (z.re ^ 2 + z.im ^ 2) + 2 * z.re := by nlinarith
    have := mul_nonneg (sub_nonneg.2 ht) hpos
    have := mul_nonneg (sub_nonneg.2 ht) hpos'
    rintro (h | h) <;> nlinarith
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset hray)
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have ht := le_max_right 1 ((|C| + 1) / ‖z‖)
  have := hC _ ⟨_, le_max_left 1 ((|C| + 1) / ‖z‖), rfl⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))] at this
  rw [div_le_iff₀ hzn] at ht
  linarith [le_abs_self C]

@[category API, AMS 51]
private lemma isBoundedKGon_two_two {R : Set ℂ} :
    IsBoundedKGon 2 2 R ↔ R = lens ∨ R = lune₁ ∨ R = lune₂ := by
  have hS {z : ℂ} : z ∈ (sphere 1 2 ∪ sphere (-1) 2)ᶜ ↔
      (z ∈ ball 1 2 ∨ z ∉ closedBall 1 2) ∧
        (z ∈ ball (-1) 2 ∨ z ∉ closedBall (-1) 2) := by
    simp only [Set.mem_compl_iff, Set.mem_union, mem_sphere, mem_ball, mem_closedBall,
      not_le, not_or]
    exact and_congr lt_or_lt_iff_ne.symm lt_or_lt_iff_ne.symm
  have hc {c : ℂ} : IsOpen (closedBall c 2)ᶜ := isClosed_closedBall.isOpen_compl
  have hd {c : ℂ} : Disjoint (ball c 2) (closedBall c 2)ᶜ :=
    Set.disjoint_left.2 fun _ h h' => h' (ball_subset_closedBall h)
  -- the component of a point of each bounded piece is that piece
  have cc_lens {z : ℂ} (hz : z ∈ lens) :
      connectedComponentIn (sphere 1 2 ∪ sphere (-1) 2)ᶜ z = lens := by
    refine connectedComponentIn_eq (isOpen_ball.inter isOpen_ball) (hc.union hc)
      (Q := (closedBall 1 2)ᶜ ∪ (closedBall (-1) 2)ᶜ) ?_ ?_ ?_ ((convex_ball _ _).inter
        (convex_ball _ _)).isPreconnected ?_ hz
    · exact Set.disjoint_union_right.2 ⟨hd.mono_left Set.inter_subset_left,
        hd.mono_left Set.inter_subset_right⟩
    · intro w hw; rw [hS] at hw; simp only [Set.mem_union, Set.mem_inter_iff]; tauto
    · refine Set.inter_eq_right.2 fun w hw => hS.2 ⟨.inl hw.1, .inl hw.2⟩
    · exact hS.2 ⟨.inl hz.1, .inl hz.2⟩
  have cc_lune₁ {z : ℂ} (hz : z ∈ lune₁) :
      connectedComponentIn (sphere 1 2 ∪ sphere (-1) 2)ᶜ z = lune₁ := by
    refine connectedComponentIn_eq (isOpen_ball.inter hc) (hc.union isOpen_ball)
      (Q := (closedBall 1 2)ᶜ ∪ ball (-1) 2) ?_ ?_ ?_ isPreconnected_lune₁ ?_ hz
    · exact Set.disjoint_union_right.2 ⟨hd.mono_left Set.inter_subset_left,
        (hd.symm.mono_left Set.inter_subset_right)⟩
    · intro w hw; rw [hS] at hw; simp only [Set.mem_union, Set.mem_inter_iff]; tauto
    · refine Set.inter_eq_right.2 fun w hw => hS.2 ⟨.inl hw.1, .inr hw.2⟩
    · exact hS.2 ⟨.inl hz.1, .inr hz.2⟩
  have cc_lune₂ {z : ℂ} (hz : z ∈ lune₂) :
      connectedComponentIn (sphere 1 2 ∪ sphere (-1) 2)ᶜ z = lune₂ := by
    refine connectedComponentIn_eq (isOpen_ball.inter hc) (isOpen_ball.union hc)
      (Q := ball 1 2 ∪ (closedBall (-1) 2)ᶜ) ?_ ?_ ?_ isPreconnected_lune₂ ?_ hz
    · exact Set.disjoint_union_right.2 ⟨hd.symm.mono_left Set.inter_subset_right,
        hd.mono_left Set.inter_subset_left⟩
    · intro w hw; rw [hS] at hw; simp only [Set.mem_union, Set.mem_inter_iff]; tauto
    · refine Set.inter_eq_right.2 fun w hw => hS.2 ⟨.inr hw.2, .inl hw.1⟩
    · exact hS.2 ⟨.inr hz.2, .inl hz.1⟩
  have h0 : (0 : ℂ) ∈ lens := by simp only [lens]; coords; norm_num
  have h2 : (2 : ℂ) ∈ lune₁ := by simp only [lune₁]; coords; norm_num
  have h2' : (-2 : ℂ) ∈ lune₂ := by simp only [lune₂]; coords; norm_num
  simp only [IsBoundedKGon, IsRegion, figure_two]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hb, -⟩
    obtain ⟨h₁ | h₁, h₂ | h₂⟩ := hS.1 hz
    · exact .inl (cc_lens ⟨h₁, h₂⟩)
    · exact .inr (.inl (cc_lune₁ ⟨h₁, h₂⟩))
    · exact .inr (.inr (cc_lune₂ ⟨h₂, h₁⟩))
    · exact absurd hb (not_isBounded h₁ h₂)
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, hS.2 ⟨.inl h0.1, .inl h0.2⟩, (cc_lens h0).symm⟩,
        isBounded_ball.subset Set.inter_subset_left,
        by rw [sides_lens, Set.encard_pair aIn_ne_bIn]; rfl⟩
    · exact ⟨⟨2, hS.2 ⟨.inl h2.1, .inr h2.2⟩, (cc_lune₁ h2).symm⟩,
        isBounded_ball.subset Set.inter_subset_left,
        by rw [sides_lune₁, Set.encard_pair aOut_ne_bIn]; rfl⟩
    · exact ⟨⟨-2, hS.2 ⟨.inr h2'.2, .inl h2'.1⟩, (cc_lune₂ h2').symm⟩,
        isBounded_ball.subset Set.inter_subset_left,
        by rw [sides_lune₂, Set.encard_pair bOut_ne_aIn]; rfl⟩

/-- $T(2,2) = 3$: the two circles of radius $2$ centred at $\pm 1$ bound a lens and two lunes,
and each of these three regions is a $2$-gon. -/
@[category test, AMS 51]
theorem t_2_2 : {R | IsBoundedKGon 2 2 R}.encard = 3 := by
  have h0 : (0 : ℂ) ∈ lens := by simp only [lens]; coords; norm_num
  have h2 : (2 : ℂ) ∈ lune₁ := by simp only [lune₁]; coords; norm_num
  have n0₁ : (0 : ℂ) ∉ lune₁ := by simp only [lune₁]; coords; norm_num
  have n0₂ : (0 : ℂ) ∉ lune₂ := by simp only [lune₂]; coords; norm_num
  have n2₂ : (2 : ℂ) ∉ lune₂ := by simp only [lune₂]; coords; norm_num
  refine Set.encard_eq_three.2 ⟨lens, lune₁, lune₂, fun h => n0₁ (h ▸ h0),
    fun h => n0₂ (h ▸ h0), fun h => n2₂ (h ▸ h2), ?_⟩
  ext R
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, isBoundedKGon_two_two]

end TwoTwo

/--
"Conjecture: the only value for $n$ which leads to the creation of $2$-gons is $n = 2$."
-/
@[category research open, AMS 5 51]
theorem conjecture (n : ℕ) (hn : 2 ≤ n) : (∃ R, IsBoundedKGon n 2 R) ↔ n = 2 := by
  sorry

end OeisA359061
