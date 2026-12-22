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
# Hadwiger's conjecture on dissection into orthoschemes

An *orthoscheme* (or path simplex) in $d$-dimensional space is a simplex whose vertices can be
ordered $v_0, v_1, \dots, v_d$ so that the successive edge vectors $v_1 - v_0, \dots, v_d - v_{d-1}$
are pairwise orthogonal. In the plane an orthoscheme is a right triangle.

Hadwiger (1956) conjectured that there is a function $f$ such that every $d$-dimensional simplex
can be dissected into at most $f(d)$ orthoschemes. A dissection is a representation of the simplex
as a union of orthoschemes with pairwise disjoint interiors.

The conjecture is known in small dimensions: every triangle splits into at most $2$ right
triangles, every tetrahedron into at most $12$ orthoschemes (Lenhard 1960; optimal by Böhm 1980),
and dimensions $4$ and $5$ have finite bounds. It is open for all $d > 5$.

Points of $d$-space are `EuclideanSpace ℝ (Fin d)`. A dissection is allowed to use orthoschemes
of lower dimension (degenerate ones), which does not change the problem.

*References:*
- [Wikipedia: Dissection into orthoschemes](https://en.wikipedia.org/wiki/Dissection_into_orthoschemes)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- [Le60] H.-C. Lenhard, *Zerlegung von Tetraedern in Orthogonaltetraeder*, Elem. Math. 15 (1960).
- [Bö80] J. Böhm, *Zu Coxeters Integrationsmethode in gekrümmten Räumen*, Math. Nachr. 99 (1980).
-/

@[expose] public section

namespace DissectionIntoOrthoschemes

open scoped RealInnerProductSpace

/-- Euclidean $d$-space. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A $d$-dimensional **simplex** is the convex hull of $d + 1$ affinely independent points. -/
@[category API, AMS 52]
def IsSimplex (d : ℕ) (S : Set (Space d)) : Prop :=
  ∃ p : Fin (d + 1) → Space d, AffineIndependent ℝ p ∧ S = convexHull ℝ (Set.range p)

/-- An **orthoscheme** in $d$-space is the convex hull of points $v_0, \dots, v_d$ such that the
successive edge vectors $v_{i+1} - v_i$ are pairwise orthogonal. -/
@[category API, AMS 52]
def IsOrthoscheme (d : ℕ) (T : Set (Space d)) : Prop :=
  ∃ v : Fin (d + 1) → Space d, T = convexHull ℝ (Set.range v) ∧
    ∀ i j : Fin d, i ≠ j → inner ℝ (v i.succ - v i.castSucc) (v j.succ - v j.castSucc) = 0

/-- A finite family $P$ of orthoschemes **dissects** $S$ if the members of $P$ cover $S$ and have
pairwise disjoint interiors. -/
@[category API, AMS 52]
def IsDissection (d : ℕ) (S : Set (Space d)) (P : Finset (Set (Space d))) : Prop :=
  (∀ T ∈ P, IsOrthoscheme d T) ∧ ⋃ T ∈ P, T = S ∧
    (P : Set (Set (Space d))).Pairwise fun T U ↦ Disjoint (interior T) (interior U)

/-- The point $(x, y)$ of the plane. -/
@[category API, AMS 52]
noncomputable def pt (x y : ℝ) : Space 2 := !₂[x, y]

/-- The right triangle with vertices $(0,0)$, $(1,0)$, $(0,1)$. -/
@[category API, AMS 52]
noncomputable def rightTriangle : Set (Space 2) := convexHull ℝ {pt 0 0, pt 1 0, pt 0 1}

/-- The equilateral triangle with vertices $(0,0)$, $(2,0)$, $(1, \sqrt 3)$. -/
@[category API, AMS 52]
noncomputable def equilateralTriangle : Set (Space 2) :=
  convexHull ℝ {pt 0 0, pt 2 0, pt 1 (Real.sqrt 3)}

/-- The right triangle is an orthoscheme, via the ordering $(1,0), (0,0), (0,1)$. -/
@[category test, AMS 52]
theorem rightTriangle_isOrthoscheme : IsOrthoscheme 2 rightTriangle := by
  refine ⟨![pt 1 0, pt 0 0, pt 0 1], ?_, ?_⟩
  · simp only [rightTriangle, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pt, PiLp.inner_apply, Fin.sum_univ_two]


/-- The inner product of two plane points given by coordinates. -/
@[category API, AMS 52]
theorem inner_pt (a b c d : ℝ) : inner ℝ (pt a b) (pt c d) = a * c + b * d := by
  simp [pt, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

@[category API, AMS 52]
theorem pt_sub (a b c d : ℝ) : pt a b - pt c d = pt (a - c) (b - d) := by
  ext i; fin_cases i <;> simp [pt]

@[category API, AMS 52]
theorem pt_eq_iff (a b c d : ℝ) : pt a b = pt c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa [pt] using congrArg (fun p : Space 2 ↦ p 0) h,
      by simpa [pt] using congrArg (fun p : Space 2 ↦ p 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Every point of the plane is given by its two coordinates. -/
@[category API, AMS 52]
theorem eq_pt (x : Space 2) : x = pt (x 0) (x 1) := by
  ext i; fin_cases i <;> simp [pt]

/-- The vertices of the equilateral triangle, as a finset. -/
@[category API, AMS 52]
noncomputable def equiVertices : Finset (Space 2) := {pt 0 0, pt 2 0, pt 1 (Real.sqrt 3)}

@[category API, AMS 52]
theorem coe_equiVertices : (equiVertices : Set (Space 2)) = {pt 0 0, pt 2 0, pt 1 (Real.sqrt 3)} := by
  simp [equiVertices]

@[category API, AMS 52]
theorem sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

@[category API, AMS 52]
theorem pt_ne_pt {a b c d : ℝ} (h : a ≠ c ∨ b ≠ d) : pt a b ≠ pt c d := by
  rw [Ne, pt_eq_iff]; tauto

/-- Every point of the equilateral triangle is a convex combination of its three vertices. -/
@[category API, AMS 52]
theorem exists_barycentric (x : Space 2) (hx : x ∈ equilateralTriangle) : ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ x = a • pt 0 0 + b • pt 2 0 + c • pt 1 (Real.sqrt 3) := by
  rw [equilateralTriangle] at hx
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hwx⟩ := mem_convexHull_iff_exists_fintype.1 hx
  classical
  let A := pt 0 0; let B := pt 2 0; let C := pt 1 (Real.sqrt 3)
  refine ⟨∑ i ∈ Finset.univ.filter (fun i ↦ z i = A), w i,
    ∑ i ∈ Finset.univ.filter (fun i ↦ z i = B ∧ z i ≠ A), w i,
    ∑ i ∈ Finset.univ.filter (fun i ↦ z i ≠ A ∧ z i ≠ B), w i, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ ↦ hw0 i
  · exact Finset.sum_nonneg fun i _ ↦ hw0 i
  · exact Finset.sum_nonneg fun i _ ↦ hw0 i
  · rw [← hw1, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hBA : B ≠ A := by intro h; have := congrArg (fun p : Space 2 ↦ p 0) h; simp [A, B, pt] at this
    by_cases hA : z i = A <;> by_cases hB : z i = B <;> simp [hA, hB, hBA]
  · rw [← hwx]
    simp only [Finset.sum_filter, Finset.sum_smul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hBA : B ≠ A := by intro h; have := congrArg (fun p : Space 2 ↦ p 0) h; simp [A, B, pt] at this
    have hCB : C ≠ B := by
      intro h; have := congrArg (fun p : Space 2 ↦ p 1) h; simp [C, B, pt] at this
    have hCA : C ≠ A := by
      intro h; have := congrArg (fun p : Space 2 ↦ p 1) h; simp [C, A, pt] at this
    have hzi : z i = A ∨ z i = B ∨ z i = C := hz i
    rcases hzi with h | h | h <;> simp [h, hBA, hCB, hCA, A, B, C]

/-- Coordinates of a convex combination of the three vertices. -/
@[category API, AMS 52]
theorem coords_of_barycentric {x : Space 2} {a b c : ℝ}
    (hx : x = a • pt 0 0 + b • pt 2 0 + c • pt 1 (Real.sqrt 3)) :
    x 0 = 2 * b + c ∧ x 1 = Real.sqrt 3 * c := by
  subst hx
  constructor <;> simp [pt] <;> ring

/-- Points of the equilateral triangle have $y \ge 0$. -/
@[category API, AMS 52]
theorem equilateral_snd_nonneg {x : Space 2} (hx : x ∈ equilateralTriangle) : 0 ≤ x 1 := by
  obtain ⟨a, b, c, ha, hb, hc, _, hx⟩ := exists_barycentric x hx
  rw [(coords_of_barycentric hx).2]
  positivity

/-- Points of the equilateral triangle have $y \le \sqrt 3$. -/
@[category API, AMS 52]
theorem equilateral_snd_le {x : Space 2} (hx : x ∈ equilateralTriangle) : x 1 ≤ Real.sqrt 3 := by
  obtain ⟨a, b, c, ha, hb, hc, habc, hx⟩ := exists_barycentric x hx
  rw [(coords_of_barycentric hx).2]
  nlinarith [sqrt3_pos]

/-- A point of the equilateral triangle with $y = \sqrt 3$ is the top vertex. -/
@[category API, AMS 52]
theorem equilateral_top {x : Space 2} (hx : x ∈ equilateralTriangle) (h : x 1 = Real.sqrt 3) :
    x = pt 1 (Real.sqrt 3) := by
  obtain ⟨a, b, c, ha, hb, hc, habc, hx⟩ := exists_barycentric x hx
  obtain ⟨hx0, hx1⟩ := coords_of_barycentric hx
  rw [h] at hx1
  have hc1 : c = 1 := by nlinarith [sqrt3_pos]
  have ha0 : a = 0 := by linarith
  have hb0 : b = 0 := by linarith
  conv_lhs => rw [eq_pt x]
  rw [pt_eq_iff]
  constructor
  · rw [hx0]; linarith
  · exact h

/-- A point of the equilateral triangle on the base line $y = 0$ has $0 \le x \le 2$. -/
@[category API, AMS 52]
theorem equilateral_base {x : Space 2} (hx : x ∈ equilateralTriangle) (h : x 1 = 0) :
    0 ≤ x 0 ∧ x 0 ≤ 2 := by
  obtain ⟨a, b, c, ha, hb, hc, habc, hx⟩ := exists_barycentric x hx
  obtain ⟨hx0, hx1⟩ := coords_of_barycentric hx
  rw [h] at hx1
  have hc0 : c = 0 := by nlinarith [sqrt3_pos]
  constructor <;> nlinarith
@[category API, AMS 52]
theorem combo_coord (y z : Space 2) (a b : ℝ) (k : Fin 2) : (a • y + b • z) k = a * y k + b * z k := by
  simp

/-- If a convex combination of two reals equals a common upper bound, both equal it. -/
@[category API, AMS 52]
theorem eq_of_combo_eq_max {a b y z s : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hc : s = a * y + b * z) (hy : y ≤ s) (hz : z ≤ s) : y = s ∧ z = s := by
  constructor <;> by_contra hne
  · have hlt : y < s := lt_of_le_of_ne hy hne
    have h1 : 0 < a * (s - y) := mul_pos ha (sub_pos.2 hlt)
    have h2 : 0 ≤ b * (s - z) := mul_nonneg hb.le (sub_nonneg.2 hz)
    have h3 : a * (s - y) + b * (s - z) = 0 := by
      have hb' : b = 1 - a := by linarith
      subst hb'; subst hc; ring
    linarith
  · have hlt : z < s := lt_of_le_of_ne hz hne
    have h1 : 0 ≤ a * (s - y) := mul_nonneg ha.le (sub_nonneg.2 hy)
    have h2 : 0 < b * (s - z) := mul_pos hb (sub_pos.2 hlt)
    have h3 : a * (s - y) + b * (s - z) = 0 := by
      have hb' : b = 1 - a := by linarith
      subst hb'; subst hc; ring
    linarith

/-- If a convex combination of two reals equals a common lower bound, both equal it. -/
@[category API, AMS 52]
theorem eq_of_combo_eq_min {a b y z s : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hc : s = a * y + b * z) (hy : s ≤ y) (hz : s ≤ z) : y = s ∧ z = s := by
  have := eq_of_combo_eq_max (y := -y) (z := -z) (s := -s) ha hb hab (by linarith) (by linarith) (by linarith)
  constructor <;> linarith [this.1, this.2]

/-- The top vertex is an extreme point of the equilateral triangle. -/
@[category API, AMS 52]
theorem top_extreme : pt 1 (Real.sqrt 3) ∈ equilateralTriangle.extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ _ (by simp), ?_⟩
  intro y hy z hz hseg
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hc := combo_coord y z a b 1
  rw [hcomb] at hc
  simp [pt] at hc
  obtain ⟨hy', hz'⟩ := eq_of_combo_eq_max ha hb hab hc (equilateral_snd_le hy) (equilateral_snd_le hz)
  exact ⟨equilateral_top hy hy', equilateral_top hz hz'⟩

/-- The left vertex is an extreme point of the equilateral triangle. -/
@[category API, AMS 52]
theorem left_extreme : pt 0 0 ∈ equilateralTriangle.extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ _ (by simp), ?_⟩
  intro y hy z hz hseg
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hc1 := combo_coord y z a b 1
  rw [hcomb] at hc1
  simp [pt] at hc1
  obtain ⟨hy1, hz1⟩ := eq_of_combo_eq_min ha hb hab hc1 (equilateral_snd_nonneg hy) (equilateral_snd_nonneg hz)
  have hyb := equilateral_base hy hy1
  have hzb := equilateral_base hz hz1
  have hc0 := combo_coord y z a b 0
  rw [hcomb] at hc0
  simp [pt] at hc0
  obtain ⟨hy0, hz0⟩ := eq_of_combo_eq_min ha hb hab hc0 hyb.1 hzb.1
  constructor
  · rw [eq_pt y, pt_eq_iff]; exact ⟨hy0, hy1⟩
  · rw [eq_pt z, pt_eq_iff]; exact ⟨hz0, hz1⟩

/-- The right vertex is an extreme point of the equilateral triangle. -/
@[category API, AMS 52]
theorem right_extreme : pt 2 0 ∈ equilateralTriangle.extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ _ (by simp), ?_⟩
  intro y hy z hz hseg
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hc1 := combo_coord y z a b 1
  rw [hcomb] at hc1
  simp [pt] at hc1
  obtain ⟨hy1, hz1⟩ := eq_of_combo_eq_min ha hb hab hc1 (equilateral_snd_nonneg hy) (equilateral_snd_nonneg hz)
  have hyb := equilateral_base hy hy1
  have hzb := equilateral_base hz hz1
  have hc0 := combo_coord y z a b 0
  rw [hcomb] at hc0
  simp [pt] at hc0
  obtain ⟨hy0, hz0⟩ := eq_of_combo_eq_max ha hb hab hc0 hyb.2 hzb.2
  constructor
  · rw [eq_pt y, pt_eq_iff]; exact ⟨hy0, hy1⟩
  · rw [eq_pt z, pt_eq_iff]; exact ⟨hz0, hz1⟩

/-- Pythagoras for the path of an orthoscheme in the plane. -/
@[category API, AMS 52]
theorem pythagoras_of_inner_eq_zero {x y z : Space 2} (h : inner ℝ (y - x) (z - y) = 0) :
    dist x z ^ 2 = dist x y ^ 2 + dist y z ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have : x - z = -((y - x) + (z - y)) := by abel
  rw [this, norm_neg, norm_add_sq_real, h, norm_sub_rev x y, norm_sub_rev y z]
  ring

@[category API, AMS 52]
theorem dist_pt_sq (a b c d : ℝ) : dist (pt a b) (pt c d) ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp [pt, Fin.sum_univ_two, sq_abs]

/-- The equilateral triangle is not an orthoscheme: its vertices are its only extreme points, so
an orthoscheme ordering would list them, but no two sides of an equilateral triangle are
perpendicular. -/
@[category test, AMS 52]
theorem equilateralTriangle_not_isOrthoscheme : ¬ IsOrthoscheme 2 equilateralTriangle := by
  rintro ⟨v, hv, horth⟩
  have hmem : ∀ x ∈ ({pt 0 0, pt 2 0, pt 1 (Real.sqrt 3)} : Set (Space 2)), x ∈ Set.range v := by
    intro x hx
    have hext : x ∈ equilateralTriangle.extremePoints ℝ := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact left_extreme
      · exact right_extreme
      · exact top_extreme
    rw [hv] at hext
    exact extremePoints_convexHull_subset hext
  have hA := hmem (pt 0 0) (by simp)
  have hB := hmem (pt 2 0) (by simp)
  have hC := hmem (pt 1 (Real.sqrt 3)) (by simp)
  obtain ⟨iA, hiA⟩ := hA
  obtain ⟨iB, hiB⟩ := hB
  obtain ⟨iC, hiC⟩ := hC
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have dAB : dist (pt 0 0) (pt 2 0) ^ 2 = 4 := by rw [dist_pt_sq]; norm_num
  have dAC : dist (pt 0 0) (pt 1 (Real.sqrt 3)) ^ 2 = 4 := by rw [dist_pt_sq]; nlinarith
  have dBC : dist (pt 2 0) (pt 1 (Real.sqrt 3)) ^ 2 = 4 := by rw [dist_pt_sq]; nlinarith
  have hpy := pythagoras_of_inner_eq_zero (horth 0 1 (by decide))
  have hsub : ∀ k, v k = pt 0 0 ∨ v k = pt 2 0 ∨ v k = pt 1 (Real.sqrt 3) := by
    intro k
    by_contra hk
    push Not at hk
    -- if v k is not a vertex, the three vertices occupy the other two indices: impossible
    have hcount : ∀ x ∈ ({pt 0 0, pt 2 0, pt 1 (Real.sqrt 3)} : Set (Space 2)),
        ∃ i, i ≠ k ∧ v i = x := by
      intro x hx
      obtain ⟨i, hi⟩ := hmem x hx
      refine ⟨i, ?_, hi⟩
      rintro rfl
      rcases hx with rfl | rfl | rfl
      · exact hk.1 hi
      · exact hk.2.1 hi
      · exact hk.2.2 hi
    obtain ⟨iA', hiA', hvA⟩ := hcount (pt 0 0) (by simp)
    obtain ⟨iB', hiB', hvB⟩ := hcount (pt 2 0) (by simp)
    obtain ⟨iC', hiC', hvC⟩ := hcount (pt 1 (Real.sqrt 3)) (by simp)
    have hAB' : iA' ≠ iB' := by
      rintro rfl; rw [hvA] at hvB; exact pt_ne_pt (Or.inl (by norm_num)) hvB
    have hAC' : iA' ≠ iC' := by
      rintro rfl; rw [hvA] at hvC; exact pt_ne_pt (Or.inr (Ne.symm sqrt3_pos.ne')) hvC
    have hBC' : iB' ≠ iC' := by
      rintro rfl; rw [hvB] at hvC; exact pt_ne_pt (Or.inr (Ne.symm sqrt3_pos.ne')) hvC
    have key : ∀ a b c k : Fin 3, a ≠ k → b ≠ k → c ≠ k → a ≠ b → a ≠ c → b ≠ c → False := by
      intro a b c k; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases k <;> decide
    exact key iA' iB' iC' k hiA' hiB' hiC' hAB' hAC' hBC'
  have hpy := pythagoras_of_inner_eq_zero (horth 0 1 (by decide))
  have hdist : ∀ x y : Space 2, (x = pt 0 0 ∨ x = pt 2 0 ∨ x = pt 1 (Real.sqrt 3)) →
      (y = pt 0 0 ∨ y = pt 2 0 ∨ y = pt 1 (Real.sqrt 3)) → x ≠ y → dist x y ^ 2 = 4 := by
    intro x y hx hy hxy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact dAB
    · exact dAC
    · rw [dist_comm]; exact dAB
    · exact absurd rfl hxy
    · exact dBC
    · rw [dist_comm]; exact dAC
    · rw [dist_comm]; exact dBC
    · exact absurd rfl hxy
  -- no two consecutive points of the path coincide, else the hull is a segment
  have hseg : ∀ a b : Space 2, ∀ w : Fin 3 → Space 2, Set.range w ⊆ ({a, b} : Set (Space 2)) →
      ¬ equilateralTriangle = convexHull ℝ (Set.range w) := by
    intro a b w hw heq
    have hsub2 : equilateralTriangle ⊆ affineSpan ℝ ({a, b} : Set (Space 2)) := by
      rw [heq]
      refine (convexHull_min (hw.trans (subset_affineSpan ℝ _))
        (affineSpan ℝ ({a, b} : Set (Space 2))).convex).trans ?_
      exact fun x hx ↦ hx
    have hcol : Collinear ℝ ({pt 0 0, pt 2 0, pt 1 (Real.sqrt 3)} : Set (Space 2)) := by
      have hsub3 : ({pt 0 0, pt 2 0, pt 1 (Real.sqrt 3)} : Set (Space 2)) ⊆
          affineSpan ℝ ({a, b} : Set (Space 2)) :=
        Set.insert_subset (hsub2 (subset_convexHull ℝ _ (by simp)))
          (Set.insert_subset (hsub2 (subset_convexHull ℝ _ (by simp)))
            (Set.singleton_subset_iff.2 (hsub2 (subset_convexHull ℝ _ (by simp)))))
      have h := collinear_pair ℝ a b
      rw [collinear_iff_rank_le_one] at h ⊢
      refine le_trans (Submodule.rank_mono ?_) h
      rw [← direction_affineSpan]
      intro x hx
      have := AffineSubspace.direction_le (affineSpan_le.2 hsub3) hx; rwa [direction_affineSpan] at this
    have hd : ∀ x y : Space 2, (x = pt 0 0 ∨ x = pt 2 0 ∨ x = pt 1 (Real.sqrt 3)) →
        (y = pt 0 0 ∨ y = pt 2 0 ∨ y = pt 1 (Real.sqrt 3)) → x ≠ y → dist x y = 2 := by
      intro x y hx hy hxy
      have := hdist x y hx hy hxy
      nlinarith [dist_nonneg (x := x) (y := y)]
    have key : ∀ x y z : Space 2, Wbtw ℝ x y z →
        (x = pt 0 0 ∨ x = pt 2 0 ∨ x = pt 1 (Real.sqrt 3)) →
        (y = pt 0 0 ∨ y = pt 2 0 ∨ y = pt 1 (Real.sqrt 3)) →
        (z = pt 0 0 ∨ z = pt 2 0 ∨ z = pt 1 (Real.sqrt 3)) → x ≠ y → y ≠ z → x ≠ z → False := by
      intro x y z hw hx hy hz hxy hyz hxz
      have := hw.dist_add_dist
      rw [hd x y hx hy hxy, hd y z hy hz hyz, hd x z hx hz hxz] at this
      norm_num at this
    have nAB : pt 0 0 ≠ pt 2 0 := pt_ne_pt (Or.inl (by norm_num))
    have nAC : pt 0 0 ≠ pt 1 (Real.sqrt 3) := pt_ne_pt (Or.inr (Ne.symm sqrt3_pos.ne'))
    have nBC : pt 2 0 ≠ pt 1 (Real.sqrt 3) := pt_ne_pt (Or.inr (Ne.symm sqrt3_pos.ne'))
    rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
    · exact key _ _ _ h (by simp) (by simp)
        (by simp) nAB nBC nAC
    · exact key _ _ _ h (by simp) (by simp)
        (by simp) nBC nAC.symm nAB.symm
    · exact key _ _ _ h (by simp) (by simp)
        (by simp) nAC.symm nAB nBC.symm
  have h01 : v 0 ≠ v 1 := by
    intro h
    apply hseg (v 1) (v 2) v _ hv
    rintro x ⟨k, rfl⟩
    fin_cases k <;> simp_all
  have h12 : v 1 ≠ v 2 := by
    intro h
    apply hseg (v 0) (v 1) v _ hv
    rintro x ⟨k, rfl⟩
    fin_cases k <;> simp_all
  have e0 : dist (v 0) (v 1) ^ 2 = 4 := hdist _ _ (hsub 0) (hsub 1) h01
  have e1 : dist (v 1) (v 2) ^ 2 = 4 := hdist _ _ (hsub 1) (hsub 2) h12
  by_cases h02 : v 0 = v 2
  · have hp := hpy
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hp
    have h2 : v (Fin.succ 1) = v 2 := rfl
    rw [h2, h02, dist_self] at hp
    have e1' : dist (v 1) (v 2) ^ 2 = 4 := e1
    rw [h02] at e0
    rw [dist_comm] at e0
    nlinarith
  · have e2 : dist (v 0) (v 2) ^ 2 = 4 := hdist _ _ (hsub 0) (hsub 2) h02
    have hp := hpy
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hp
    have h2 : v (Fin.succ 1) = v 2 := rfl
    rw [h2] at hp
    rw [e2, e0, e1] at hp
    linarith

/-- A single orthoscheme is a dissection of itself. -/
@[category test, AMS 52]
theorem isDissection_singleton_rightTriangle : IsDissection 2 rightTriangle {rightTriangle} := by
  refine ⟨fun T hT ↦ by rw [Finset.mem_singleton.1 hT]; exact rightTriangle_isOrthoscheme, ?_, ?_⟩
  · simp
  · intro T hT U hU hTU
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hT hU
    exact absurd (hT.trans hU.symm) hTU

/--
**Hadwiger's conjecture on dissection into orthoschemes** (1956). There is a function $f$ such
that every $d$-dimensional simplex can be dissected into at most $f(d)$ orthoschemes. This is
known for $d \le 5$ and open for every $d > 5$.
-/
@[category research open, AMS 52]
theorem hadwiger_dissection_into_orthoschemes :
    ∃ f : ℕ → ℕ, ∀ (d : ℕ) (S : Set (Space d)), IsSimplex d S →
      ∃ P : Finset (Set (Space d)), IsDissection d S P ∧ P.card ≤ f d := by
  sorry

end DissectionIntoOrthoschemes
