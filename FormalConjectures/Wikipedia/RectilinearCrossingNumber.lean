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
# The rectilinear crossing number of the complete graph

The *rectilinear crossing number* $\overline{\operatorname{cr}}(G)$ of a graph $G$ is the least
number of crossings in a drawing of $G$ in the plane in which every edge is a straight line
segment.

For the complete graph $K_n$, a straight-line drawing is given by placing the $n$ vertices at
$n$ points of the plane, no three on a line. Two edges cross exactly when their four endpoints
are in convex position, so $\overline{\operatorname{cr}}(K_n)$ is the least number of convex
quadrilaterals determined by $n$ points in the plane, no three on a line.

The values are $0, 0, 0, 0, 1, 3, 9, 19, 36, 62, \dots$ for $n = 1, 2, 3, \dots$
(OEIS A014540). They are known for $n \leq 27$, but no general formula is known, and the problem
of determining $\overline{\operatorname{cr}}(K_n)$ is open. The rectilinear crossing number is
closely related to Sylvester's four point problem: the probability that four random points in a
convex region are in convex position.

*References:*
- [Wikipedia: Crossing number (graph theory)](https://en.wikipedia.org/wiki/Crossing_number_(graph_theory))
- [OEIS A014540](https://oeis.org/A014540)
- A. Brodsky, S. Durocher, E. Gethner, *The rectilinear crossing number of $K_{10}$ is 62*,
  Electron. J. Combin. 8 (2001), R23.
- B. M. Ábrego, S. Fernández-Merchant, J. Leaños, G. Salazar, *The maximum number of halving
  lines and the rectilinear crossing number of $K_n$ for $n \leq 27$*, Electron. Notes Discrete
  Math. 30 (2008), 261–266.
-/

@[expose] public section

open EuclideanGeometry

namespace RectilinearCrossingNumber

/-- The point $(x, y)$ of the plane. -/
def pt (x y : ℝ) : ℝ² := !₂[x, y]

@[simp, category API, AMS 52] theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl

@[simp, category API, AMS 52] theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl

/-- Three points of the plane are collinear exactly when the cross product of the vectors from the
first to the other two vanishes. -/
@[category API, AMS 52]
theorem collinear_iff_cross (a b c : ℝ²) :
    Collinear ℝ ({a, b, c} : Set ℝ²) ↔
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · rintro ⟨p₀, v, h⟩
    obtain ⟨r₁, hr₁⟩ := h a (by simp)
    obtain ⟨r₂, hr₂⟩ := h b (by simp)
    obtain ⟨r₃, hr₃⟩ := h c (by simp)
    have hb0 : b 0 - a 0 = (r₂ - r₁) * v 0 := by
      rw [hr₁, hr₂]; simp [vadd_eq_add]; ring
    have hb1 : b 1 - a 1 = (r₂ - r₁) * v 1 := by
      rw [hr₁, hr₂]; simp [vadd_eq_add]; ring
    have hc0 : c 0 - a 0 = (r₃ - r₁) * v 0 := by
      rw [hr₁, hr₃]; simp [vadd_eq_add]; ring
    have hc1 : c 1 - a 1 = (r₃ - r₁) * v 1 := by
      rw [hr₁, hr₃]; simp [vadd_eq_add]; ring
    rw [hb0, hb1, hc0, hc1]; ring
  · intro h
    by_cases hab : a = b
    · subst hab
      refine ⟨a, c - a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · refine ⟨a, b - a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · have hcoord : ∀ r : ℝ, p = r • (b - a) +ᵥ a ↔
            (p 0 - a 0 = r * (b 0 - a 0) ∧ p 1 - a 1 = r * (b 1 - a 1)) := by
          intro r
          constructor
          · intro hr
            rw [hr]; simp [vadd_eq_add]
          · rintro ⟨h0, h1⟩
            ext i
            fin_cases i
            · simp [vadd_eq_add]; linarith
            · simp [vadd_eq_add]; linarith
        by_cases hb0 : b 0 - a 0 = 0
        · have hb1 : b 1 - a 1 ≠ 0 := by
            intro hb1
            apply hab
            ext i
            fin_cases i
            · show a 0 = b 0; linarith
            · show a 1 = b 1; linarith
          refine ⟨(p 1 - a 1) / (b 1 - a 1), (hcoord _).2 ⟨?_, ?_⟩⟩
          · have hp0 : p 0 - a 0 = 0 := by
              have h2 : (b 1 - a 1) * (p 0 - a 0) = 0 := by rw [hb0] at h; linarith
              exact (mul_eq_zero.1 h2).resolve_left hb1
            rw [hp0, hb0]; ring
          · field_simp
        · refine ⟨(p 0 - a 0) / (b 0 - a 0), (hcoord _).2 ⟨?_, ?_⟩⟩
          · field_simp
          · field_simp
            linarith [h]


/-- A linear functional on the plane, given by two coefficients. -/
def lin (α β : ℝ) (p : ℝ²) : ℝ := α * p 0 + β * p 1

/-- If a point of the convex hull of `S` is given, then for every linear functional some point of
`S` attains at least the same value. Contrapositively, a point that is strictly above every point
of `S` for some linear functional is not in the convex hull. -/
@[category API, AMS 52]
theorem exists_le_lin_of_mem_convexHull {S : Set ℝ²} {x : ℝ²} (hx : x ∈ convexHull ℝ S)
    (α β : ℝ) : ∃ y ∈ S, lin α β x ≤ lin α β y := by
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
  by_contra hcon
  push Not at hcon
  have hsum : lin α β (∑ i, w i • z i) = ∑ i, w i * lin α β (z i) := by
    simp only [lin, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hle : ∑ i, w i * lin α β (z i) < ∑ i, w i * lin α β (∑ i, w i • z i) := by
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_left (hcon (z j) (hz j)).le (hw₀ j)
    · obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
        by_contra hall
        push Not at hall
        have : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith
      exact ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hcon (z j) (hz j)) hj⟩
  rw [← hsum] at hle
  have hw1 : ∑ i, w i * lin α β (∑ i, w i • z i) = lin α β (∑ i, w i • z i) := by
    rw [← Finset.sum_mul, hw₁, one_mul]
  rw [hw1] at hle
  exact lt_irrefl _ hle

/-- The number of convex quadrilaterals determined by a finite point set `P`: the number of
four-element subsets of `P` that are in convex position. -/
noncomputable def convexQuadCount (P : Finset ℝ²) : ℕ :=
  Set.ncard {S : Finset ℝ² | S ⊆ P ∧ S.card = 4 ∧ ConvexIndep (S : Set ℝ²)}

/-- The set of numbers of convex quadrilaterals determined by sets of `n` points in the plane with
no three on a line. -/
def crossingCounts (n : ℕ) : Set ℕ :=
  {m | ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧ convexQuadCount P = m}

/-- The rectilinear crossing number $\overline{\operatorname{cr}}(K_n)$ of the complete graph on
`n` vertices: the least number of convex quadrilaterals determined by `n` points in the plane, no
three on a line. -/
noncomputable def rectilinearCrossingNumber (n : ℕ) : ℕ := sInf (crossingCounts n)


/-! ### The four points of a triangle with an interior point -/

/-- The vertices of a triangle together with an interior point. -/
noncomputable def triangleWithInterior : Finset ℝ² := {pt 0 0, pt 3 0, pt 0 3, pt 1 1}

@[category test, AMS 52]
theorem triangleWithInterior_card : triangleWithInterior.card = 4 := by
  simp only [triangleWithInterior]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  all_goals (simp [pt])


/-- Three explicit points with nonzero cross product are not collinear. -/
@[category API, AMS 52]
theorem not_collinear_of_cross {a b c : ℝ²}
    (h : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set ℝ²) := fun hc => h ((collinear_iff_cross a b c).1 hc)

@[category test, AMS 52]
theorem triangleWithInterior_nontrilinear : NonTrilinear (triangleWithInterior : Set ℝ²) := by
  intro x hx y hy z hz hxy hyz hxz
  simp only [triangleWithInterior, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hxz
    | (apply not_collinear_of_cross; simp [pt]; first | done | norm_num)


/-- The interior point `(1, 1)` is the barycentre of the triangle. -/
@[category API, AMS 52]
theorem interior_mem_convexHull :
    pt 1 1 ∈ convexHull ℝ ({pt 0 0, pt 3 0, pt 0 3} : Set ℝ²) := by
  refine mem_convexHull_of_exists_fintype (ι := Fin 3) ![1/3, 1/3, 1/3]
    ![pt 0 0, pt 3 0, pt 0 3] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · intro i; fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp [Fin.sum_univ_three, pt]

@[category API, AMS 52]
theorem triangleWithInterior_not_convexIndep :
    ¬ ConvexIndep (triangleWithInterior : Set ℝ²) := by
  intro h
  have hmem : pt 1 1 ∈ (triangleWithInterior : Set ℝ²) := by
    simp [triangleWithInterior]
  apply h (pt 1 1) hmem
  have hsub : ({pt 0 0, pt 3 0, pt 0 3} : Set ℝ²) ⊆
      (triangleWithInterior : Set ℝ²) \ {pt 1 1} := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, triangleWithInterior, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff]
    rcases hp with rfl | rfl | rfl <;> (refine ⟨by simp, ?_⟩; simp [pt])
  exact convexHull_mono hsub interior_mem_convexHull


@[category API, AMS 52]
theorem finite_quads (P : Finset ℝ²) :
    {S : Finset ℝ² | S ⊆ P ∧ S.card = 4 ∧ ConvexIndep (S : Set ℝ²)}.Finite :=
  (P.powerset.finite_toSet).subset fun _ hS => Finset.mem_powerset.2 hS.1

@[category test, AMS 52]
theorem triangleWithInterior_count : convexQuadCount triangleWithInterior = 0 := by
  rw [convexQuadCount, Set.ncard_eq_zero (finite_quads _)]
  rw [Set.eq_empty_iff_forall_notMem]
  rintro S ⟨hsub, hcard, hconv⟩
  have hS : S = triangleWithInterior :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, triangleWithInterior_card])
  subst hS
  exact triangleWithInterior_not_convexIndep hconv


/-! ### Points on a parabola -/

/-- The first `n` points `(k, k²)` on the parabola. -/
noncomputable def parabola (n : ℕ) : Finset ℝ² := (Finset.range n).image fun k : ℕ => pt k (k ^ 2)

@[category test, AMS 52]
theorem parabola_card (n : ℕ) : (parabola n).card = n := by
  rw [parabola, Finset.card_image_of_injective _ ?_, Finset.card_range]
  intro a b h
  have := congrArg (fun p : ℝ² => p 0) h
  simpa [pt] using this

@[category test, AMS 52]
theorem parabola_nontrilinear (n : ℕ) : NonTrilinear (parabola n : Set ℝ²) := by
  intro x hx y hy z hz hxy hyz hxz
  simp only [parabola, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range] at hx hy hz
  obtain ⟨a, -, rfl⟩ := hx
  obtain ⟨b, -, rfl⟩ := hy
  obtain ⟨c, -, rfl⟩ := hz
  have hab : (a : ℝ) ≠ b := fun h => hxy (by rw [show (a : ℝ) = b from h])
  have hbc : (b : ℝ) ≠ c := fun h => hyz (by rw [show (b : ℝ) = c from h])
  have hac : (a : ℝ) ≠ c := fun h => hxz (by rw [show (a : ℝ) = c from h])
  rw [collinear_iff_cross]
  simp only [pt_zero, pt_one]
  intro h
  have hfac : ((b : ℝ) - a) * ((c : ℝ) - a) * ((c : ℝ) - b) = 0 := by linear_combination h
  rcases mul_eq_zero.1 hfac with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hab (by linarith)
    · exact hac (by linarith)
  · exact hbc (by linarith)

@[category test, AMS 52]
theorem crossingCounts_nonempty (n : ℕ) : (crossingCounts n).Nonempty :=
  ⟨_, parabola n, parabola_card n, parabola_nontrilinear n, rfl⟩


/-! ### Small values -/

/-- A set with fewer than four points determines no convex quadrilateral. -/
@[category API, AMS 52]
theorem convexQuadCount_eq_zero_of_card_lt {P : Finset ℝ²} (hP : P.card < 4) :
    convexQuadCount P = 0 := by
  rw [convexQuadCount, Set.ncard_eq_zero (finite_quads _)]
  rw [Set.eq_empty_iff_forall_notMem]
  rintro S ⟨hsub, hcard, -⟩
  have := Finset.card_le_card hsub
  omega

@[category test, AMS 52]
theorem rectilinearCrossingNumber_eq_zero_of_lt_four {n : ℕ} (hn : n < 4) :
    rectilinearCrossingNumber n = 0 := by
  have hmem : 0 ∈ crossingCounts n :=
    ⟨parabola n, parabola_card n, parabola_nontrilinear n,
      convexQuadCount_eq_zero_of_card_lt (by rw [parabola_card]; exact hn)⟩
  exact Nat.sInf_eq_zero.2 (Or.inl hmem)

/-- The rectilinear crossing number of `K₄` is `0`: a triangle with an interior point gives a
straight-line drawing of `K₄` without crossings. -/
@[category test, AMS 52]
theorem rectilinearCrossingNumber_four : rectilinearCrossingNumber 4 = 0 := by
  have hmem : 0 ∈ crossingCounts 4 :=
    ⟨triangleWithInterior, triangleWithInterior_card, triangleWithInterior_nontrilinear,
      triangleWithInterior_count⟩
  exact Nat.sInf_eq_zero.2 (Or.inl hmem)


/-- Every subset of the parabola points is in convex position: the point `(j, j²)` is the unique
minimiser of the linear functional `(x, y) ↦ y - 2 j x`, since `k² - 2 j k + j² = (k - j)²`. -/
@[category test, AMS 52]
theorem parabola_subset_convexIndep (n : ℕ) {S : Finset ℝ²} (hS : S ⊆ parabola n) :
    ConvexIndep (S : Set ℝ²) := by
  intro a ha hmem
  have haP : a ∈ parabola n := hS ha
  simp only [parabola, Finset.mem_image, Finset.mem_range] at haP
  obtain ⟨j, -, rfl⟩ := haP
  obtain ⟨y, hy, hle⟩ := exists_le_lin_of_mem_convexHull hmem (2 * j) (-1)
  have hyS : y ∈ S := hy.1
  have hyne : y ≠ pt j (j ^ 2) := hy.2
  have hyP : y ∈ parabola n := hS hyS
  simp only [parabola, Finset.mem_image, Finset.mem_range] at hyP
  obtain ⟨k, -, rfl⟩ := hyP
  have hkj : (k : ℝ) ≠ j := by
    intro h; apply hyne; rw [h]
  simp only [lin, pt_zero, pt_one] at hle
  have hpos : 0 < ((k : ℝ) - j) ^ 2 := by
    have : (k : ℝ) - j ≠ 0 := sub_ne_zero.2 hkj
    positivity
  nlinarith [hpos]

/-- The parabola points are in convex position, so every four of them form a convex
quadrilateral. Hence `n` points on a parabola determine `binom(n, 4)` convex quadrilaterals. -/
@[category test, AMS 52]
theorem convexQuadCount_parabola (n : ℕ) : convexQuadCount (parabola n) = n.choose 4 := by
  rw [convexQuadCount]
  have hset : {S : Finset ℝ² | S ⊆ parabola n ∧ S.card = 4 ∧ ConvexIndep (S : Set ℝ²)} =
      ↑((parabola n).powersetCard 4) := by
    ext S
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, parabola_subset_convexIndep n h.1⟩⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_powersetCard, parabola_card]

/-- The rectilinear crossing number of `Kₙ` is at most `binom(n, 4)`. -/
@[category test, AMS 52]
theorem rectilinearCrossingNumber_le_choose (n : ℕ) :
    rectilinearCrossingNumber n ≤ n.choose 4 := by
  apply Nat.sInf_le
  exact ⟨parabola n, parabola_card n, parabola_nontrilinear n, convexQuadCount_parabola n⟩


/-! ### Five points: a triangle with two interior points -/

/-- A triangle with two interior points. -/
noncomputable def triangleWithTwoInterior : Finset ℝ² :=
  {pt 0 0, pt 6 0, pt 0 6, pt 1 1, pt 2 3}

@[category test, AMS 52]
theorem triangleWithTwoInterior_card : triangleWithTwoInterior.card = 5 := by
  simp only [triangleWithTwoInterior]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals (simp [pt])

@[category test, AMS 52]
theorem triangleWithTwoInterior_nontrilinear :
    NonTrilinear (triangleWithTwoInterior : Set ℝ²) := by
  intro x hx y hy z hz hxy hyz hxz
  simp only [triangleWithTwoInterior, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hxz
    | (apply not_collinear_of_cross; simp [pt]; first | done | norm_num)


/-- A four-element subset of a five-element set is the set with one element erased. -/
@[category API, AMS 52]
theorem exists_eq_erase_of_card_eq_four {S P : Finset ℝ²} (hsub : S ⊆ P) (hS : S.card = 4)
    (hP : P.card = 5) : ∃ x ∈ P, S = P.erase x := by
  have hcard : (P \ S).card = 1 := by rw [Finset.card_sdiff_of_subset hsub, hP, hS]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard
  have hxP : x ∈ P \ S := by rw [hx]; exact Finset.mem_singleton_self x
  refine ⟨x, (Finset.mem_sdiff.1 hxP).1, ?_⟩
  ext y
  constructor
  · intro hy
    refine Finset.mem_erase.2 ⟨?_, hsub hy⟩
    rintro rfl
    exact (Finset.mem_sdiff.1 hxP).2 hy
  · intro hy
    obtain ⟨hyx, hyP⟩ := Finset.mem_erase.1 hy
    by_contra hyS
    have : y ∈ P \ S := Finset.mem_sdiff.2 ⟨hyP, hyS⟩
    rw [hx, Finset.mem_singleton] at this
    exact hyx this

/-- If some point of `S` lies in the convex hull of the other points of `S`, then `S` is not in
convex position. -/
@[category API, AMS 52]
theorem not_convexIndep_of_mem_convexHull {S : Set ℝ²} {x : ℝ²} (hx : x ∈ S)
    (hmem : x ∈ convexHull ℝ (S \ {x})) : ¬ ConvexIndep S := fun h => h x hx hmem


/-- A point of `S` that lies in the convex hull of three other points of `S` witnesses that `S` is
not in convex position. -/
@[category API, AMS 52]
theorem not_convexIndep_of_mem_triangle {S : Finset ℝ²} {x a b c : ℝ²} (hx : x ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hmem : x ∈ convexHull ℝ ({a, b, c} : Set ℝ²)) : ¬ ConvexIndep (S : Set ℝ²) := by
  refine not_convexIndep_of_mem_convexHull (Finset.mem_coe.2 hx) (convexHull_mono ?_ hmem)
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  refine ⟨?_, ?_⟩
  · rcases hp with rfl | rfl | rfl
    · exact Finset.mem_coe.2 ha
    · exact Finset.mem_coe.2 hb
    · exact Finset.mem_coe.2 hc
  · simp only [Set.mem_singleton_iff]
    rcases hp with rfl | rfl | rfl
    · exact hxa.symm
    · exact hxb.symm
    · exact hxc.symm

/-- A point of `S` that strictly maximises some linear functional on `S` is not in the convex hull
of the other points, so it does not prevent convex position. -/
@[category API, AMS 52]
theorem notMem_convexHull_sdiff_of_lin_lt {S : Finset ℝ²} {x : ℝ²} (α β : ℝ)
    (h : ∀ y ∈ S, y ≠ x → lin α β y < lin α β x) :
    x ∉ convexHull ℝ ((S : Set ℝ²) \ {x}) := by
  intro hmem
  obtain ⟨y, hy, hle⟩ := exists_le_lin_of_mem_convexHull hmem α β
  exact absurd hle (not_le.2 (h y (Finset.mem_coe.1 hy.1) hy.2))


@[category API, AMS 52]
theorem mem_triangle_D_ABC : pt 1 1 ∈ convexHull ℝ ({pt 0 0, pt 6 0, pt 0 6} : Set ℝ²) := by
  refine mem_convexHull_of_exists_fintype (ι := Fin 3) ![2/3, 1/6, 1/6]
    ![pt 0 0, pt 6 0, pt 0 6] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · intro i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp [Fin.sum_univ_three, pt]

@[category API, AMS 52]
theorem mem_triangle_E_ABC : pt 2 3 ∈ convexHull ℝ ({pt 0 0, pt 6 0, pt 0 6} : Set ℝ²) := by
  refine mem_convexHull_of_exists_fintype (ι := Fin 3) ![1/6, 1/3, 1/2]
    ![pt 0 0, pt 6 0, pt 0 6] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · intro i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp [Fin.sum_univ_three, pt] <;> norm_num

@[category API, AMS 52]
theorem mem_triangle_D_ABE : pt 1 1 ∈ convexHull ℝ ({pt 0 0, pt 6 0, pt 2 3} : Set ℝ²) := by
  refine mem_convexHull_of_exists_fintype (ι := Fin 3) ![11/18, 1/18, 1/3]
    ![pt 0 0, pt 6 0, pt 2 3] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · intro i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp [Fin.sum_univ_three, pt]; norm_num

@[category API, AMS 52]
theorem mem_triangle_E_BCD : pt 2 3 ∈ convexHull ℝ ({pt 6 0, pt 0 6, pt 1 1} : Set ℝ²) := by
  refine mem_convexHull_of_exists_fintype (ι := Fin 3) ![7/24, 11/24, 1/4]
    ![pt 6 0, pt 0 6, pt 1 1] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · intro i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp [Fin.sum_univ_three, pt] <;> norm_num


/-- The four-element subsets of `triangleWithTwoInterior` obtained by erasing one point. -/
@[category API, AMS 52]
theorem erase_cases {x : ℝ²} (hx : x ∈ triangleWithTwoInterior) :
    x = pt 0 0 ∨ x = pt 6 0 ∨ x = pt 0 6 ∨ x = pt 1 1 ∨ x = pt 2 3 := by
  simpa [triangleWithTwoInterior] using hx

@[category test, AMS 52]
theorem triangleWithTwoInterior_count : convexQuadCount triangleWithTwoInterior = 1 := by
  rw [convexQuadCount]
  have hset : {S : Finset ℝ² | S ⊆ triangleWithTwoInterior ∧ S.card = 4 ∧
      ConvexIndep (S : Set ℝ²)} = {triangleWithTwoInterior.erase (pt 6 0)} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hsub, hcard, hconv⟩
      obtain ⟨x, hx, rfl⟩ :=
        exists_eq_erase_of_card_eq_four hsub hcard triangleWithTwoInterior_card
      rcases erase_cases hx with rfl | rfl | rfl | rfl | rfl
      · -- erase (0,0): (2,3) is inside the triangle (6,0), (0,6), (1,1)
        exfalso
        refine not_convexIndep_of_mem_triangle (x := pt 2 3) (a := pt 6 0) (b := pt 0 6)
          (c := pt 1 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ mem_triangle_E_BCD hconv
        all_goals simp [triangleWithTwoInterior, pt]
      · rfl
      · -- erase (0,6): (1,1) is inside the triangle (0,0), (6,0), (2,3)
        exfalso
        refine not_convexIndep_of_mem_triangle (x := pt 1 1) (a := pt 0 0) (b := pt 6 0)
          (c := pt 2 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ mem_triangle_D_ABE hconv
        all_goals simp [triangleWithTwoInterior, Finset.mem_erase, pt]
      · -- erase (1,1): (2,3) is inside the triangle (0,0), (6,0), (0,6)
        exfalso
        refine not_convexIndep_of_mem_triangle (x := pt 2 3) (a := pt 0 0) (b := pt 6 0)
          (c := pt 0 6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ mem_triangle_E_ABC hconv
        all_goals simp [triangleWithTwoInterior, Finset.mem_erase, pt]
      · -- erase (2,3): (1,1) is inside the triangle (0,0), (6,0), (0,6)
        exfalso
        refine not_convexIndep_of_mem_triangle (x := pt 1 1) (a := pt 0 0) (b := pt 6 0)
          (c := pt 0 6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ mem_triangle_D_ABC hconv
        all_goals simp [triangleWithTwoInterior, Finset.mem_erase, pt]
    · rintro rfl
      refine ⟨Finset.erase_subset _ _, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem (by simp [triangleWithTwoInterior]),
          triangleWithTwoInterior_card]
      · intro a ha hmem
        simp only [Finset.mem_coe, Finset.mem_erase, triangleWithTwoInterior, Finset.mem_insert,
          Finset.mem_singleton] at ha
        obtain ⟨hane, ha⟩ := ha
        rcases ha with rfl | rfl | rfl | rfl | rfl
        · refine notMem_convexHull_sdiff_of_lin_lt (α := -6) (β := -6) ?_ hmem
          intro y hy hyne
          simp only [Finset.mem_erase, triangleWithTwoInterior, Finset.mem_insert,
            Finset.mem_singleton] at hy
          rcases hy.2 with rfl | rfl | rfl | rfl | rfl
          all_goals norm_num [lin, pt] at *
        · refine notMem_convexHull_sdiff_of_lin_lt (α := 0) (β := 0) ?_ hmem
          intro y hy hyne
          simp only [Finset.mem_erase, triangleWithTwoInterior, Finset.mem_insert,
            Finset.mem_singleton] at hy
          rcases hy.2 with rfl | rfl | rfl | rfl | rfl
          all_goals norm_num [lin, pt] at *
        · refine notMem_convexHull_sdiff_of_lin_lt (α := -6) (β := 1) ?_ hmem
          intro y hy hyne
          simp only [Finset.mem_erase, triangleWithTwoInterior, Finset.mem_insert,
            Finset.mem_singleton] at hy
          rcases hy.2 with rfl | rfl | rfl | rfl | rfl
          all_goals norm_num [lin, pt] at *
        · refine notMem_convexHull_sdiff_of_lin_lt (α := 3) (β := -2) ?_ hmem
          intro y hy hyne
          simp only [Finset.mem_erase, triangleWithTwoInterior, Finset.mem_insert,
            Finset.mem_singleton] at hy
          rcases hy.2 with rfl | rfl | rfl | rfl | rfl
          all_goals norm_num [lin, pt] at *
        · refine notMem_convexHull_sdiff_of_lin_lt (α := 1) (β := 0) ?_ hmem
          intro y hy hyne
          simp only [Finset.mem_erase, triangleWithTwoInterior, Finset.mem_insert,
            Finset.mem_singleton] at hy
          rcases hy.2 with rfl | rfl | rfl | rfl | rfl
          all_goals norm_num [lin, pt] at *
  rw [hset, Set.ncard_singleton]


/-- The rectilinear crossing number of `K₅` is at most `1`: a triangle with two interior points
determines exactly one convex quadrilateral. -/
@[category test, AMS 52]
theorem rectilinearCrossingNumber_five_le : rectilinearCrossingNumber 5 ≤ 1 := by
  apply Nat.sInf_le
  exact ⟨triangleWithTwoInterior, triangleWithTwoInterior_card,
    triangleWithTwoInterior_nontrilinear, triangleWithTwoInterior_count⟩

/-- The answer to the rectilinear crossing number problem for complete graphs. -/
def rectilinear_crossing_number.answer : ℕ → ℕ := sorry

/--
**The rectilinear crossing number of the complete graph.**

What is the rectilinear crossing number $\overline{\operatorname{cr}}(K_n)$ of the complete graph
on $n$ vertices, that is, the least number of crossings in a drawing of $K_n$ in which all edges
are straight line segments? Equivalently, what is the least number of convex quadrilaterals
determined by a set of $n$ points in the plane, no three on a line?
-/
@[category research open, question value, AMS 5 52]
theorem rectilinear_crossing_number (n : ℕ) :
    rectilinearCrossingNumber n = rectilinear_crossing_number.answer n := by
  sorry

end RectilinearCrossingNumber
