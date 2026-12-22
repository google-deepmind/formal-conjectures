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
# The Tammes problem

The *Tammes problem*, posed by the botanist P. M. L. Tammes in 1930, asks how to place $n$ points
on the unit sphere in $\mathbb{R}^3$ so that the smallest distance between any two of them is as
large as possible. Equivalently, it asks for the largest radius such that $n$ equal spherical caps
of that radius can be placed on the sphere without overlapping.

The optimal configurations and the optimal separation are known for $2 \leq n \leq 14$ and for
$n = 24$, but are open in general.

*References:*
- [Wikipedia: Tammes problem](https://en.wikipedia.org/wiki/Tammes_problem)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- P. M. L. Tammes, *On the origin of number and arrangement of the places of exit on the surface of
  pollen-grains*, Recueil des travaux botaniques néerlandais 27 (1930), 1–84.
- O. R. Musin and A. S. Tarasov, *The Tammes problem for $N = 14$*, Experimental Mathematics 24
  (2015), 460–468.
-/

@[expose] public section

open scoped EuclideanGeometry

namespace TammesProblem

/-- A finite set of points on the unit sphere in $\mathbb{R}^3$ whose points are pairwise at
least `d` apart. -/
def IsSphericalConfiguration (P : Finset ℝ³) (d : ℝ) : Prop :=
  (∀ p ∈ P, ‖p‖ = 1) ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d ≤ dist x y

/-- The largest minimum distance achievable by `n` points on the unit sphere. -/
noncomputable def tammesSeparation (n : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ P : Finset ℝ³, P.card = n ∧ IsSphericalConfiguration P d}

/-- The answer to the Tammes problem. -/
def tammes_problem.answer : ℕ → ℝ := sorry

/--
**The Tammes problem.** What is the largest minimum distance between two of $n$ points placed on
the unit sphere in $\mathbb{R}^3$?
-/
@[category research open, question value, AMS 52]
theorem tammes_problem (n : ℕ) (hn : 2 ≤ n) :
    tammesSeparation n = tammes_problem.answer n := by
  sorry


/-- The square of the distance between two points of $\mathbb{R}^3$. -/
@[category API, AMS 52]
theorem dist_sq_eq_coords (x y : ℝ³) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

/-- The square of the norm of a point of $\mathbb{R}^3$. -/
@[category API, AMS 52]
theorem norm_sq_eq_coords (x : ℝ³) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, sq_abs]

/-- Two points on the unit sphere are at most distance $2$ apart. -/
@[category API, AMS 52]
theorem dist_le_two_of_norm_eq_one {x y : ℝ³} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dist x y ≤ 2 :=
  (dist_le_norm_add_norm x y).trans (by rw [hx, hy]; norm_num)


/-- The point with coordinates $(a, b, c)$. -/
@[category API, AMS 52]
def pt (a b c : ℝ) : ℝ³ := !₂[a, b, c]

@[category API, AMS 52, simp] theorem pt_apply_zero (a b c : ℝ) : pt a b c 0 = a := rfl
@[category API, AMS 52, simp] theorem pt_apply_one (a b c : ℝ) : pt a b c 1 = b := rfl
@[category API, AMS 52, simp] theorem pt_apply_two (a b c : ℝ) : pt a b c 2 = c := rfl

@[category API, AMS 52]
theorem norm_pt {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : ‖pt a b c‖ = 1 := by
  have h2 : ‖pt a b c‖ ^ 2 = 1 := by rw [norm_sq_eq_coords]; simpa using h
  nlinarith [norm_nonneg (pt a b c)]

@[category API, AMS 52]
theorem dist_pt {a b c a' b' c' d : ℝ} (hd : 0 ≤ d)
    (h : (a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2 = d ^ 2) : dist (pt a b c) (pt a' b' c') = d := by
  have h2 : dist (pt a b c) (pt a' b' c') ^ 2 = d ^ 2 := by rw [dist_sq_eq_coords]; simpa using h
  exact (sq_eq_sq₀ dist_nonneg hd).mp h2

/-- The set of achievable separations for `n` points is bounded above by $2$, for `n ≥ 2`. -/
@[category API, AMS 52]
theorem bddAbove_separations {n : ℕ} (hn : 2 ≤ n) :
    BddAbove {d : ℝ | ∃ P : Finset ℝ³, P.card = n ∧ IsSphericalConfiguration P d} := by
  refine ⟨2, ?_⟩
  rintro d ⟨P, hP, hsphere, hsep⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  exact (hsep x hx y hy hxy).trans (dist_le_two_of_norm_eq_one (hsphere x hx) (hsphere y hy))

/-- A configuration of `n` points with separation `d` shows `d ≤ tammesSeparation n`. -/
@[category API, AMS 52]
theorem le_tammesSeparation {n : ℕ} (hn : 2 ≤ n) {P : Finset ℝ³} (hP : P.card = n)
    {d : ℝ} (h : IsSphericalConfiguration P d) : d ≤ tammesSeparation n :=
  le_csSup (bddAbove_separations hn) ⟨P, hP, h⟩

/-! ### Two points -/

/-- Two antipodal points. -/
@[category API, AMS 52]
noncomputable def twoPoints : Finset ℝ³ := {pt 1 0 0, pt (-1) 0 0}

@[category API, AMS 52]
theorem twoPoints_card : twoPoints.card = 2 := by
  apply Finset.card_pair
  intro h
  have := congrArg (fun p : ℝ³ => p 0) h
  simp at this
  norm_num at this

@[category API, AMS 52]
theorem twoPoints_config : IsSphericalConfiguration twoPoints 2 := by
  have hd : dist (pt 1 0 0) (pt (-1) 0 0) = 2 := dist_pt (by norm_num) (by norm_num)
  constructor
  · intro p hp
    simp only [twoPoints, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact norm_pt (by norm_num)
    · exact norm_pt (by norm_num)
  · intro x hx y hy hxy
    simp only [twoPoints, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hd.ge
    · rw [dist_comm]; exact hd.ge
    · exact absurd rfl hxy

/-- Two antipodal points are distance $2$ apart, and no two points on the sphere are farther
apart, so the Tammes separation for two points is $2$. -/
@[category test, AMS 52]
theorem tammesSeparation_two : tammesSeparation 2 = 2 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨2, twoPoints, twoPoints_card, twoPoints_config⟩
    rintro d ⟨P, hP, hsphere, hsep⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    exact (hsep x hx y hy hxy).trans (dist_le_two_of_norm_eq_one (hsphere x hx) (hsphere y hy))
  · exact le_tammesSeparation le_rfl twoPoints_card twoPoints_config


/-! ### Three points -/

/-- The squared distances between three unit vectors add up to at most $9$. -/
@[category API, AMS 52]
theorem sum_dist_sq_le_nine {a b c : ℝ³} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2 ≤ 9 := by
  have h1 := dist_sq_eq_coords a b
  have h2 := dist_sq_eq_coords b c
  have h3 := dist_sq_eq_coords c a
  have na := norm_sq_eq_coords a
  have nb := norm_sq_eq_coords b
  have nc := norm_sq_eq_coords c
  have ns := norm_sq_eq_coords (a + b + c)
  have hnn := norm_nonneg (a + b + c)
  rw [ha] at na; rw [hb] at nb; rw [hc] at nc
  simp only [PiLp.add_apply] at ns
  nlinarith [ns, hnn]

/-- Any three points on the unit sphere have two points at distance at most $\sqrt 3$. -/
@[category API, AMS 52]
theorem exists_dist_le_sqrt_three {a b c : ℝ³} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) :
    dist a b ≤ Real.sqrt 3 ∨ dist b c ≤ Real.sqrt 3 ∨ dist c a ≤ Real.sqrt 3 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have s1 := sum_dist_sq_le_nine ha hb hc
  have q1 : 3 < dist a b ^ 2 := by
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg 3]
  have q2 : 3 < dist b c ^ 2 := by
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg 3]
  have q3 : 3 < dist c a ^ 2 := by
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg 3]
  linarith

/-- The vertices of an equilateral triangle on the equator. -/
noncomputable def threePoints : Finset ℝ³ :=
  {pt 1 0 0, pt (-1 / 2) (Real.sqrt 3 / 2) 0, pt (-1 / 2) (-Real.sqrt 3 / 2) 0}


@[category API, AMS 52]
theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

@[category API, AMS 52]
theorem threePoints_card : threePoints.card = 3 := by
  have hs := sqrt_three_sq
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [threePoints, Finset.card_insert_of_notMem, Finset.card_pair]
  · intro h
    have := congrArg (fun p : ℝ³ => p 1) h
    simp at this
    nlinarith
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h; have := congrArg (fun p : ℝ³ => p 0) h; simp at this; norm_num at this
    · intro h; have := congrArg (fun p : ℝ³ => p 0) h; simp at this; norm_num at this

@[category API, AMS 52]
theorem threePoints_config : IsSphericalConfiguration threePoints (Real.sqrt 3) := by
  have hs := sqrt_three_sq
  have hp : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have d12 : dist (pt 1 0 0) (pt (-1 / 2) (Real.sqrt 3 / 2) 0) = Real.sqrt 3 :=
    dist_pt hp (by nlinarith)
  have d13 : dist (pt 1 0 0) (pt (-1 / 2) (-Real.sqrt 3 / 2) 0) = Real.sqrt 3 :=
    dist_pt hp (by nlinarith)
  have d23 : dist (pt (-1 / 2) (Real.sqrt 3 / 2) 0) (pt (-1 / 2) (-Real.sqrt 3 / 2) 0) =
      Real.sqrt 3 := dist_pt hp (by nlinarith)
  constructor
  · intro p hp'
    simp only [threePoints, Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact norm_pt (by norm_num)
    · exact norm_pt (by nlinarith)
    · exact norm_pt (by nlinarith)
  · intro x hx y hy hxy
    simp only [threePoints, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact d12.ge
      | exact d13.ge
      | exact d23.ge
      | (rw [dist_comm]; first | exact d12.ge | exact d13.ge | exact d23.ge)

/-- The vertices of an equilateral triangle inscribed in a great circle are $\sqrt 3$ apart, and
this is optimal, so the Tammes separation for three points is $\sqrt 3$. -/
@[category test, AMS 52]
theorem tammesSeparation_three : tammesSeparation 3 = Real.sqrt 3 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, threePoints, threePoints_card, threePoints_config⟩
    rintro d ⟨P, hP, hsphere, hsep⟩
    obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ := Finset.card_eq_three.mp hP
    have ha : a ∈ ({a, b, c} : Finset ℝ³) := by simp
    have hb : b ∈ ({a, b, c} : Finset ℝ³) := by simp
    have hc : c ∈ ({a, b, c} : Finset ℝ³) := by simp
    rcases exists_dist_le_sqrt_three (hsphere a ha) (hsphere b hb) (hsphere c hc) with h | h | h
    · exact (hsep a ha b hb hab).trans h
    · exact (hsep b hb c hc hac).trans h
    · exact (hsep c hc a ha hbc.symm).trans h
  · exact le_tammesSeparation (by norm_num) threePoints_card threePoints_config


/-! ### Four points -/

/-- The squared distances between four unit vectors add up to at most $16$. -/
@[category API, AMS 52]
theorem sum_dist_sq_le_sixteen {a b c d : ℝ³} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hd : ‖d‖ = 1) :
    dist a b ^ 2 + dist a c ^ 2 + dist a d ^ 2 + dist b c ^ 2 + dist b d ^ 2 + dist c d ^ 2 ≤
      16 := by
  have na : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by rw [← norm_sq_eq_coords, ha]; norm_num
  have nb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1 := by rw [← norm_sq_eq_coords, hb]; norm_num
  have nc : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 1 := by rw [← norm_sq_eq_coords, hc]; norm_num
  have nd : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1 := by rw [← norm_sq_eq_coords, hd]; norm_num
  have key : ∀ i : Fin 3, (a i - b i) ^ 2 + (a i - c i) ^ 2 + (a i - d i) ^ 2 + (b i - c i) ^ 2 +
      (b i - d i) ^ 2 + (c i - d i) ^ 2 ≤ 4 * (a i ^ 2 + b i ^ 2 + c i ^ 2 + d i ^ 2) := by
    intro i
    nlinarith [sq_nonneg (a i + b i + c i + d i)]
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  rw [dist_sq_eq_coords, dist_sq_eq_coords, dist_sq_eq_coords, dist_sq_eq_coords,
    dist_sq_eq_coords, dist_sq_eq_coords]
  linarith

/-- If four unit vectors are pairwise at least `t` apart, then `t ^ 2 ≤ 8 / 3`. -/
@[category API, AMS 52]
theorem sq_le_of_four {a b c d : ℝ³} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hd : ‖d‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    (h1 : t ≤ dist a b) (h2 : t ≤ dist a c) (h3 : t ≤ dist a d) (h4 : t ≤ dist b c)
    (h5 : t ≤ dist b d) (h6 : t ≤ dist c d) : t ^ 2 ≤ 8 / 3 := by
  have s := sum_dist_sq_le_sixteen ha hb hc hd
  have key : ∀ x y : ℝ³, t ≤ dist x y → t ^ 2 ≤ dist x y ^ 2 := by
    intro x y h
    exact pow_le_pow_left₀ ht h 2
  have p1 := key a b h1
  have p2 := key a c h2
  have p3 := key a d h3
  have p4 := key b c h4
  have p5 := key b d h5
  have p6 := key c d h6
  linarith

/-- The vertices of a regular tetrahedron on the unit sphere. -/
noncomputable def fourPoints : Finset ℝ³ :=
  {pt (Real.sqrt 3 / 3) (Real.sqrt 3 / 3) (Real.sqrt 3 / 3),
    pt (Real.sqrt 3 / 3) (-Real.sqrt 3 / 3) (-Real.sqrt 3 / 3),
    pt (-Real.sqrt 3 / 3) (Real.sqrt 3 / 3) (-Real.sqrt 3 / 3),
    pt (-Real.sqrt 3 / 3) (-Real.sqrt 3 / 3) (Real.sqrt 3 / 3)}


@[category API, AMS 52]
theorem sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

/-- The distance between two distinct vertices of the tetrahedron is $\sqrt{8/3}$. -/
@[category API, AMS 52]
theorem tetra_dist {a b c a' b' c' : ℝ}
    (h : (a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2 = 8 / 3) :
    dist (pt a b c) (pt a' b' c') = Real.sqrt (8 / 3) :=
  dist_pt (Real.sqrt_nonneg _) (by rw [h, Real.sq_sqrt (by norm_num)])

/-- If four points on the unit sphere are pairwise at least `t` apart and `0 ≤ t`, then
`t ≤ √(8/3)`. -/
@[category API, AMS 52]
theorem le_sqrt_eight_thirds_of_four {a b c d : ℝ³} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    (h1 : t ≤ dist a b) (h2 : t ≤ dist a c) (h3 : t ≤ dist a d) (h4 : t ≤ dist b c)
    (h5 : t ≤ dist b d) (h6 : t ≤ dist c d) : t ≤ Real.sqrt (8 / 3) := by
  have h := sq_le_of_four ha hb hc hd ht h1 h2 h3 h4 h5 h6
  have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 3)
  nlinarith [Real.sqrt_nonneg (8 / 3)]


@[category API, AMS 52]
theorem fourPoints_card : fourPoints.card = 4 := by
  classical
  have hu : 0 < Real.sqrt 3 / 3 := by positivity [sqrt_three_pos]
  have neg : -Real.sqrt 3 / 3 < 0 := by rw [neg_div]; linarith
  set u := Real.sqrt 3 / 3
  set A := pt u u u
  set B := pt u (-u) (-u)
  set C := pt (-u) u (-u)
  set D := pt (-u) (-u) u
  have hfp : fourPoints = {A, B, C, D} := by
    simp only [fourPoints, A, B, C, D, u, neg_div]
  have hAB : A ≠ B := fun e => by have := congrArg (fun p : ℝ³ => p 1) e; simp [A, B] at this; linarith
  have hAC : A ≠ C := fun e => by have := congrArg (fun p : ℝ³ => p 0) e; simp [A, C] at this; linarith
  have hAD : A ≠ D := fun e => by have := congrArg (fun p : ℝ³ => p 0) e; simp [A, D] at this; linarith
  have hBC : B ≠ C := fun e => by have := congrArg (fun p : ℝ³ => p 0) e; simp [B, C] at this; linarith
  have hBD : B ≠ D := fun e => by have := congrArg (fun p : ℝ³ => p 0) e; simp [B, D] at this; linarith
  have hCD : C ≠ D := fun e => by have := congrArg (fun p : ℝ³ => p 1) e; simp [C, D] at this; linarith
  rw [hfp, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hCD]
  · simp [hBC, hBD]
  · simp [hAB, hAC, hAD]


@[category API, AMS 52]
theorem fourPoints_config : IsSphericalConfiguration fourPoints (Real.sqrt (8 / 3)) := by
  have h3 := sqrt_three_sq
  have hnorm : (Real.sqrt 3 / 3) ^ 2 + (Real.sqrt 3 / 3) ^ 2 + (Real.sqrt 3 / 3) ^ 2 = 1 := by
    nlinarith
  constructor
  · intro p hp
    simp only [fourPoints, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact norm_pt (by nlinarith)
    · exact norm_pt (by nlinarith)
    · exact norm_pt (by nlinarith)
    · exact norm_pt (by nlinarith)
  · intro x hx y hy hxy
    have e : ∀ a b c a' b' c' : ℝ, (a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2 = 8 / 3 →
        dist (pt a b c) (pt a' b' c') = Real.sqrt (8 / 3) := fun a b c a' b' c' h => tetra_dist h
    simp only [fourPoints, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact (e _ _ _ _ _ _ (by nlinarith)).ge

/-- The vertices of a regular tetrahedron realize separation $\sqrt{8/3}$, and this is optimal,
so the Tammes separation for four points is $\sqrt{8/3}$. -/
@[category test, AMS 52]
theorem tammesSeparation_four : tammesSeparation 4 = Real.sqrt (8 / 3) := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, fourPoints, fourPoints_card, fourPoints_config⟩
    rintro t ⟨P, hP, hsphere, hsep⟩
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hP
    have ha : a ∈ ({a, b, c, d} : Finset ℝ³) := by simp
    have hb : b ∈ ({a, b, c, d} : Finset ℝ³) := by simp
    have hc : c ∈ ({a, b, c, d} : Finset ℝ³) := by simp
    have hd : d ∈ ({a, b, c, d} : Finset ℝ³) := by simp
    by_cases ht : t ≤ 0
    · exact ht.trans (Real.sqrt_nonneg _)
    · push Not at ht
      exact le_sqrt_eight_thirds_of_four (hsphere a ha) (hsphere b hb) (hsphere c hc)
        (hsphere d hd) ht.le (hsep a ha b hb hab) (hsep a ha c hc hac) (hsep a ha d hd had)
        (hsep b hb c hc hbc) (hsep b hb d hd hbd) (hsep c hc d hd hcd)
  · exact le_tammesSeparation (by norm_num) fourPoints_card fourPoints_config

end TammesProblem
