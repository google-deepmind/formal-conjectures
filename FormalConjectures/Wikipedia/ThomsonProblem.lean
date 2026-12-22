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
# The Thomson problem

The *Thomson problem*, posed by J. J. Thomson in 1904, asks for the configuration of $n$ electrons
on the unit sphere that minimizes the electrostatic Coulomb energy
$$U = \sum_{i < j} \frac{1}{r_{ij}},$$
where $r_{ij}$ is the distance between electrons $i$ and $j$.

The minimum is known exactly only for a handful of values of $n$: $n = 2$ (antipodal points),
$n = 3$ (equilateral triangle on a great circle), $n = 4$ (regular tetrahedron),
$n = 5$ (triangular bipyramid), $n = 6$ (regular octahedron), $n = 8$ (square antiprism) and
$n = 12$ (regular icosahedron). For every other $n$ the minimum is open.

*References:*
- [Wikipedia: Thomson problem](https://en.wikipedia.org/wiki/Thomson_problem)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- J. J. Thomson, *On the structure of the atom*, Philosophical Magazine 7 (1904), 237–265.
- T. Erber and G. M. Hockney, *Equilibrium configurations of $N$ equal charges on a sphere*,
  Journal of Physics A 24 (1991), L1369–L1377.
-/

@[expose] public section

open scoped EuclideanGeometry

namespace ThomsonProblem

/-- The Coulomb energy $\sum_{p < q} 1 / \operatorname{dist}(p, q)$ of a finite set of points,
written as half the sum over ordered pairs of distinct points. -/
noncomputable def coulombEnergy (P : Finset ℝ³) : ℝ :=
  (∑ p ∈ P, ∑ q ∈ P.erase p, 1 / dist p q) / 2

/-- The minimal Coulomb energy of `n` points on the unit sphere in $\mathbb{R}^3$. -/
noncomputable def thomsonEnergy (n : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ P : Finset ℝ³, P.card = n ∧ (∀ p ∈ P, ‖p‖ = 1) ∧ e = coulombEnergy P}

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

/-- Two points on the unit sphere are at most distance $2$ apart. -/
@[category API, AMS 52]
theorem dist_le_two_of_norm_eq_one {x y : ℝ³} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dist x y ≤ 2 :=
  (dist_le_norm_add_norm x y).trans (by rw [hx, hy]; norm_num)

/-- The Coulomb energy is nonnegative. -/
@[category API, AMS 52]
theorem coulombEnergy_nonneg (P : Finset ℝ³) : 0 ≤ coulombEnergy P := by
  unfold coulombEnergy
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro p _
  apply Finset.sum_nonneg
  intro q _
  exact div_nonneg zero_le_one dist_nonneg

/-- The set of Coulomb energies of `n`-point configurations on the sphere is bounded below. -/
@[category API, AMS 52]
theorem bddBelow_energies (n : ℕ) :
    BddBelow {e : ℝ | ∃ P : Finset ℝ³, P.card = n ∧ (∀ p ∈ P, ‖p‖ = 1) ∧ e = coulombEnergy P} :=
  ⟨0, by rintro e ⟨P, -, -, rfl⟩; exact coulombEnergy_nonneg P⟩

/-- Any configuration of `n` points on the sphere gives an upper bound for `thomsonEnergy n`. -/
@[category API, AMS 52]
theorem thomsonEnergy_le {n : ℕ} {P : Finset ℝ³} (hP : P.card = n) (h : ∀ p ∈ P, ‖p‖ = 1) :
    thomsonEnergy n ≤ coulombEnergy P :=
  csInf_le (bddBelow_energies n) ⟨P, hP, h, rfl⟩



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
theorem twoPoints_sphere : ∀ p ∈ twoPoints, ‖p‖ = 1 := by
  intro p hp
  simp only [twoPoints, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact norm_pt (by norm_num)
  · exact norm_pt (by norm_num)

/-- The Coulomb energy of a pair of distinct points `a`, `b` is `1 / dist a b`. -/
@[category API, AMS 52]
theorem coulombEnergy_pair {a b : ℝ³} (hab : a ≠ b) :
    coulombEnergy {a, b} = 1 / dist a b := by
  unfold coulombEnergy
  rw [Finset.sum_pair hab]
  have e1 : ({a, b} : Finset ℝ³).erase a = {b} := by
    ext q; simp; aesop
  have e2 : ({a, b} : Finset ℝ³).erase b = {a} := by
    ext q; simp; aesop
  rw [e1, e2]
  simp [dist_comm a b]

@[category API, AMS 52]
theorem twoPoints_energy : coulombEnergy twoPoints = 1 / 2 := by
  have hne : pt 1 0 0 ≠ pt (-1) 0 0 := by
    intro h
    have := congrArg (fun p : ℝ³ => p 0) h
    simp at this
    norm_num at this
  have hd : dist (pt 1 0 0) (pt (-1) 0 0) = 2 := dist_pt (by norm_num) (by norm_num)
  rw [twoPoints, coulombEnergy_pair hne, hd]

/-- Two antipodal points have energy $1/2$, and no two points on the sphere are farther apart,
so the minimal energy of two points is $1/2$. -/
@[category test, AMS 52]
theorem thomsonEnergy_two : thomsonEnergy 2 = 1 / 2 := by
  apply le_antisymm
  · have := thomsonEnergy_le twoPoints_card twoPoints_sphere
    rwa [twoPoints_energy] at this
  · apply le_csInf
    · exact ⟨_, twoPoints, twoPoints_card, twoPoints_sphere, rfl⟩
    rintro e ⟨P, hP, hsphere, rfl⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hP
    rw [coulombEnergy_pair hab]
    have ha : ‖a‖ = 1 := hsphere a (by simp)
    have hb : ‖b‖ = 1 := hsphere b (by simp)
    have hpos : 0 < dist a b := dist_pos.mpr hab
    rw [div_le_div_iff₀ (by norm_num) hpos]
    linarith [dist_le_two_of_norm_eq_one ha hb]


/-! ### Three points -/

/-- The squared distances between three unit vectors add up to at most $9$. -/
@[category API, AMS 52]
theorem sum_dist_sq_le_nine {a b c : ℝ³} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2 ≤ 9 := by
  have na : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by rw [← norm_sq_eq_coords, ha]; norm_num
  have nb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1 := by rw [← norm_sq_eq_coords, hb]; norm_num
  have nc : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 1 := by rw [← norm_sq_eq_coords, hc]; norm_num
  have key : ∀ i : Fin 3, (a i - b i) ^ 2 + (b i - c i) ^ 2 + (c i - a i) ^ 2 ≤
      3 * (a i ^ 2 + b i ^ 2 + c i ^ 2) := by
    intro i
    nlinarith [sq_nonneg (a i + b i + c i)]
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  rw [dist_sq_eq_coords, dist_sq_eq_coords, dist_sq_eq_coords]
  linarith

/-- Cauchy–Schwarz in the form $(x + y + z)^2 \le 3 (x^2 + y^2 + z^2)$. -/
@[category API, AMS 52]
theorem sq_add_three_le (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

/-- The sum of reciprocals of three positive reals is at least $9$ divided by their sum. -/
@[category API, AMS 52]
theorem nine_div_sum_le_sum_inv {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    9 / (x + y + z) ≤ 1 / x + 1 / y + 1 / z := by
  have hs : 0 < x + y + z := by linarith
  have hxy := sq_nonneg (x - y)
  have hyz := sq_nonneg (y - z)
  have hzx := sq_nonneg (z - x)
  have key : 9 * (x * y * z) ≤ (x + y + z) * (x * y + y * z + z * x) := by
    nlinarith [mul_nonneg hx.le hxy, mul_nonneg hy.le hyz, mul_nonneg hz.le hzx]
  have e : 1 / x + 1 / y + 1 / z = (x * y + y * z + z * x) / (x * y * z) := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ hs (by positivity)]
  nlinarith [key]

/-- Three distinct points on the unit sphere have Coulomb energy at least $\sqrt 3$. -/
@[category API, AMS 52]
theorem sqrt_three_le_energy_three {a b c : ℝ³} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Real.sqrt 3 ≤ 1 / dist a b + 1 / dist b c + 1 / dist c a := by
  have hx : 0 < dist a b := dist_pos.mpr hab
  have hy : 0 < dist b c := dist_pos.mpr hbc
  have hz : 0 < dist c a := dist_pos.mpr hca
  have hsq := sum_dist_sq_le_nine ha hb hc
  have hsum : dist a b + dist b c + dist c a ≤ 3 * Real.sqrt 3 := by
    have h1 := sq_add_three_le (dist a b) (dist b c) (dist c a)
    have h2 : (dist a b + dist b c + dist c a) ^ 2 ≤ (3 * Real.sqrt 3) ^ 2 := by
      have : (3 * Real.sqrt 3) ^ 2 = 27 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [this]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2
  have h3 := nine_div_sum_le_sum_inv hx hy hz
  have hs : 0 < dist a b + dist b c + dist c a := by linarith
  have h4 : 9 / (3 * Real.sqrt 3) ≤ 9 / (dist a b + dist b c + dist c a) :=
    div_le_div_of_nonneg_left (by norm_num) hs hsum
  have h5 : 9 / (3 * Real.sqrt 3) = Real.sqrt 3 := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    field_simp
    nlinarith
  linarith

/-- The Coulomb energy of three distinct points. -/
@[category API, AMS 52]
theorem coulombEnergy_triple {a b c : ℝ³} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    coulombEnergy {a, b, c} = 1 / dist a b + 1 / dist b c + 1 / dist c a := by
  unfold coulombEnergy
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  have ea : ({a, b, c} : Finset ℝ³).erase a = {b, c} := by
    ext q; simp; aesop
  have eb : ({a, b, c} : Finset ℝ³).erase b = {a, c} := by
    ext q; simp; aesop
  have ec : ({a, b, c} : Finset ℝ³).erase c = {a, b} := by
    ext q; simp; aesop
  rw [ea, eb, ec, Finset.sum_pair hbc, Finset.sum_pair hac, Finset.sum_pair hab]
  simp only [dist_comm b a, dist_comm c b, dist_comm a c]
  ring

/-- Three vertices of an equilateral triangle on a great circle. -/
@[category API, AMS 52]
noncomputable def threePoints : Finset ℝ³ :=
  {pt 1 0 0, pt (-1 / 2) (Real.sqrt 3 / 2) 0, pt (-1 / 2) (-Real.sqrt 3 / 2) 0}

@[category API, AMS 52]
theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

@[category API, AMS 52]
theorem sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

@[category API, AMS 52]
theorem threePoints_sphere : ∀ p ∈ threePoints, ‖p‖ = 1 := by
  intro p hp
  have h3 := sqrt_three_sq
  simp only [threePoints, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact norm_pt (by norm_num)
  · exact norm_pt (by nlinarith)
  · exact norm_pt (by nlinarith)

@[category API, AMS 52]
theorem threePoints_card : threePoints.card = 3 := by
  have hp := sqrt_three_pos
  have hAB : pt 1 0 0 ≠ pt (-1 / 2) (Real.sqrt 3 / 2) 0 := fun e => by
    have := congrArg (fun p : ℝ³ => p 0) e; simp at this; norm_num at this
  have hAC : pt 1 0 0 ≠ pt (-1 / 2) (-Real.sqrt 3 / 2) 0 := fun e => by
    have := congrArg (fun p : ℝ³ => p 0) e; simp at this; norm_num at this
  have hBC : pt (-1 / 2) (Real.sqrt 3 / 2) 0 ≠ pt (-1 / 2) (-Real.sqrt 3 / 2) 0 := fun e => by
    have := congrArg (fun p : ℝ³ => p 1) e; simp at this; nlinarith
  rw [threePoints, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [hBC]
  · simp [hAB, hAC]

@[category API, AMS 52]
theorem threePoints_energy : coulombEnergy threePoints = Real.sqrt 3 := by
  have hp := sqrt_three_pos
  have h3 := sqrt_three_sq
  have hAB : pt 1 0 0 ≠ pt (-1 / 2) (Real.sqrt 3 / 2) 0 := fun e => by
    have := congrArg (fun p : ℝ³ => p 0) e; simp at this; norm_num at this
  have hAC : pt 1 0 0 ≠ pt (-1 / 2) (-Real.sqrt 3 / 2) 0 := fun e => by
    have := congrArg (fun p : ℝ³ => p 0) e; simp at this; norm_num at this
  have hBC : pt (-1 / 2) (Real.sqrt 3 / 2) 0 ≠ pt (-1 / 2) (-Real.sqrt 3 / 2) 0 := fun e => by
    have := congrArg (fun p : ℝ³ => p 1) e; simp at this; nlinarith
  have dAB : dist (pt 1 0 0) (pt (-1 / 2) (Real.sqrt 3 / 2) 0) = Real.sqrt 3 :=
    dist_pt (Real.sqrt_nonneg _) (by simp; nlinarith)
  have dAC : dist (pt 1 0 0) (pt (-1 / 2) (-Real.sqrt 3 / 2) 0) = Real.sqrt 3 :=
    dist_pt (Real.sqrt_nonneg _) (by simp; nlinarith)
  have dBC : dist (pt (-1 / 2) (Real.sqrt 3 / 2) 0) (pt (-1 / 2) (-Real.sqrt 3 / 2) 0) =
      Real.sqrt 3 :=
    dist_pt (Real.sqrt_nonneg _) (by simp; nlinarith)
  rw [threePoints, coulombEnergy_triple hAB hAC hBC, dAB, dBC, dist_comm, dAC]
  field_simp
  nlinarith

/-- The equilateral triangle on a great circle has energy $\sqrt 3$, and no three points on the
sphere have smaller energy, so the minimal energy of three points is $\sqrt 3$. -/
@[category test, AMS 52]
theorem thomsonEnergy_three : thomsonEnergy 3 = Real.sqrt 3 := by
  apply le_antisymm
  · have := thomsonEnergy_le threePoints_card threePoints_sphere
    rwa [threePoints_energy] at this
  · apply le_csInf
    · exact ⟨_, threePoints, threePoints_card, threePoints_sphere, rfl⟩
    rintro e ⟨P, hP, hsphere, rfl⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hP
    rw [coulombEnergy_triple hab hac hbc]
    exact sqrt_three_le_energy_three (hsphere a (by simp)) (hsphere b (by simp))
      (hsphere c (by simp)) hab hbc hac.symm

/-! ### One point -/

/-- A single point. -/
@[category API, AMS 52]
noncomputable def onePoint : Finset ℝ³ := {pt 1 0 0}

/-- A single point has Coulomb energy $0$, so the minimal energy of one point is $0$. -/
@[category test, AMS 52]
theorem thomsonEnergy_one : thomsonEnergy 1 = 0 := by
  have hs : ∀ p ∈ onePoint, ‖p‖ = 1 := by
    intro p hp
    simp only [onePoint, Finset.mem_singleton] at hp
    subst hp
    exact norm_pt (by norm_num)
  have he : coulombEnergy onePoint = 0 := by
    simp [coulombEnergy, onePoint]
  apply le_antisymm
  · have := thomsonEnergy_le (Finset.card_singleton (pt 1 0 0)) hs
    rw [show coulombEnergy {pt 1 0 0} = coulombEnergy onePoint from rfl, he] at this
    exact this
  · apply le_csInf
    · exact ⟨_, onePoint, Finset.card_singleton _, hs, rfl⟩
    rintro e ⟨P, -, -, rfl⟩
    exact coulombEnergy_nonneg P

/-- The answer to the Thomson problem. -/
def thomson_problem.answer : ℕ → ℝ := sorry

/--
**The Thomson problem.** What is the minimum electrostatic energy of $n$ electrons constrained to
the unit sphere, where the energy is the sum of $1 / r_{ij}$ over all pairs?
-/
@[category research open, question value, AMS 52]
theorem thomson_problem (n : ℕ) (hn : 1 ≤ n) :
    thomsonEnergy n = thomson_problem.answer n := by
  sorry

end ThomsonProblem
