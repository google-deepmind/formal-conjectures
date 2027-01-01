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
# Erdős Problem 1086

*References:*
- [erdosproblems.com/1086](https://www.erdosproblems.com/1086)
- [ErPu71] Erdős, P. and Purdy, G., *Some extremal problems in geometry*. J. Combinatorial Theory
  Ser. A 10 (1971), 246-252.
- [RaSh17] Raz, O. E. and Sharir, M., *The number of unit-area triangles in the plane: theme and
  variations*. Combinatorica 37 (2017), 1221-1240.
  [arXiv:1501.00379](https://arxiv.org/abs/1501.00379)
-/

@[expose] public section

open Filter Asymptotics
open scoped EuclideanGeometry

namespace Erdos1086

open scoped Classical in
/-- The number of triangles with vertices in `P` and area `a`: the `3`-element subsets of `P`
whose vertices `p, q, r` satisfy `|triangle_area p q r| = a`. -/
noncomputable def triangleAreaCount (P : Finset ℝ²) (a : ℝ) : ℕ :=
  ((P.powersetCard 3).filter fun T =>
    ∃ p q r : ℝ², T = {p, q, r} ∧ |EuclideanGeometry.triangle_area p q r| = a).card

/-- $g(n)$: the maximum, over all sets of $n$ points in the plane and all areas $a > 0$, of the
number of triangles of area $a$ with vertices in the set. Only positive areas count, since every
collinear triple has area $0$. The set of values is nonempty and bounded by $\binom{n}{3}$, so
`sSup` is a true maximum. -/
noncomputable def g (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (P : Finset ℝ²) (a : ℝ), P.card = n ∧ 0 < a ∧ triangleAreaCount P a = m}

/-- A set of `n` points has at most $\binom{n}{3}$ triangles of any given area. -/
@[category API, AMS 52]
theorem triangleAreaCount_le (P : Finset ℝ²) (a : ℝ) :
    triangleAreaCount P a ≤ P.card.choose 3 := by
  classical
  unfold triangleAreaCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_powersetCard 3 P).le

/-- A set of points has at most `g n` triangles of any given positive area. -/
@[category API, AMS 52]
theorem triangleAreaCount_le_g (P : Finset ℝ²) {a : ℝ} (ha : 0 < a) :
    triangleAreaCount P a ≤ g P.card := by
  refine le_csSup ⟨P.card.choose 3, ?_⟩ ⟨P, a, rfl, ha, rfl⟩
  rintro m ⟨Q, b, hQ, -, rfl⟩
  exact hQ ▸ triangleAreaCount_le Q b

def erdos_1086.answer : ℕ → ℝ := sorry

/--
Let $g(n)$ be minimal such that any set of $n$ points in $\mathbb{R}^2$ contains the vertices of
at most $g(n)$ many triangles with the same area. Estimate $g(n)$.

Only triangles of positive area are counted.
-/
@[category research open, question value, AMS 52]
theorem erdos_1086 : (fun n : ℕ ↦ (g n : ℝ)) =Θ[atTop] erdos_1086.answer := by
  sorry

/--
Erdős and Purdy [ErPu71] proved
$$n^2\log\log n \ll g(n) \ll n^{5/2}.$$

This is the lower bound.
-/
@[category research solved, AMS 52, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000008"]
theorem erdos_1086.variants.erdos_purdy_lower :
    (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (Real.log n)) =O[atTop] fun n : ℕ ↦ (g n : ℝ) := by
  sorry

/--
The upper bound of Erdős and Purdy [ErPu71] has been improved a number of times. The best known
bound is $g(n) \ll n^{20/9}$ by Raz and Sharir [RaSh17].
-/
@[category research solved, AMS 52]
theorem erdos_1086.variants.raz_sharir :
    (fun n : ℕ ↦ (g n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (20 / 9 : ℝ) := by
  sorry

/-- The area of the triangle with vertices `p`, `q`, `r` in Euclidean space of any dimension,
given by Heron's formula in the squared side lengths $a^2, b^2, c^2$:
$$16 A^2 = 2(a^2 b^2 + b^2 c^2 + c^2 a^2) - (a^4 + b^4 + c^4).$$
It depends only on the pairwise distances of the vertices. -/
noncomputable def heronArea {d : ℕ} (p q r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(2 * (dist p q ^ 2 * dist q r ^ 2 + dist q r ^ 2 * dist r p ^ 2 + dist r p ^ 2 * dist p q ^ 2) -
    (dist p q ^ 4 + dist q r ^ 4 + dist r p ^ 4)) / 4

open scoped Classical in
/-- The number of triangles with vertices in `P` and area `a`, in $\mathbb{R}^d$: the `3`-element
subsets of `P` whose vertices `p, q, r` satisfy `heronArea p q r = a`. -/
noncomputable def triangleAreaCountIn (d : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))) (a : ℝ) :
    ℕ :=
  ((P.powersetCard 3).filter fun T => ∃ p q r, T = {p, q, r} ∧ heronArea p q r = a).card

/-- $g^2_d(n)$: the maximum, over all sets of $n$ points in $\mathbb{R}^d$ and all areas $a > 0$,
of the number of triangles of area $a$ with vertices in the set. -/
noncomputable def gIn (d n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (P : Finset (EuclideanSpace ℝ (Fin d))) (a : ℝ),
    P.card = n ∧ 0 < a ∧ triangleAreaCountIn d P a = m}

/-- A set of `n` points has at most $\binom{n}{3}$ triangles of any given area. -/
@[category API, AMS 52]
theorem triangleAreaCountIn_le (d : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))) (a : ℝ) :
    triangleAreaCountIn d P a ≤ P.card.choose 3 := by
  classical
  unfold triangleAreaCountIn
  exact (Finset.card_filter_le _ _).trans (Finset.card_powersetCard 3 P).le

/-- A set of points has at most `gIn d n` triangles of any given positive area. -/
@[category API, AMS 52]
theorem triangleAreaCountIn_le_gIn (d : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))) {a : ℝ}
    (ha : 0 < a) : triangleAreaCountIn d P a ≤ gIn d P.card := by
  refine le_csSup ⟨P.card.choose 3, ?_⟩ ⟨P, a, rfl, ha, rfl⟩
  rintro m ⟨Q, b, hQ, -, rfl⟩
  exact hQ ▸ triangleAreaCountIn_le d Q b

/-- In the plane, `heronArea` is the absolute value of the oriented area `triangle_area`. -/
@[category API, AMS 52]
theorem heronArea_eq_abs_triangle_area (a b c : ℝ²) :
    heronArea a b c = |EuclideanGeometry.triangle_area a b c| := by
  have hd : ∀ x y : ℝ², dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    intro x y
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have e : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
  have hD : 2 * (dist a b ^ 2 * dist b c ^ 2 + dist b c ^ 2 * dist c a ^ 2 +
      dist c a ^ 2 * dist a b ^ 2) - (dist a b ^ 4 + dist b c ^ 4 + dist c a ^ 4) =
      (4 * (Matrix.det !![a 0, b 0, c 0; a 1, b 1, c 1; 1, 1, 1] / 2)) ^ 2 := by
    rw [e (dist a b), e (dist b c), e (dist c a), hd, hd, hd]
    simp [Matrix.det_fin_three]
    ring
  unfold heronArea
  rw [hD, EuclideanGeometry.triangle_area_eq_det, Real.sqrt_sq_eq_abs, abs_mul]
  norm_num

/-- In dimension two the distance formula recovers the original unordered count. -/
@[category API, AMS 52]
theorem triangleAreaCountIn_two (P : Finset ℝ²) (a : ℝ) :
    triangleAreaCountIn 2 P a = triangleAreaCount P a := by
  classical
  simp only [triangleAreaCountIn, triangleAreaCount, heronArea_eq_abs_triangle_area]

/-- In dimension two the extremal function agrees with the planar one. -/
@[category API, AMS 52]
theorem gIn_two (n : ℕ) : gIn 2 n = g n := by
  simp only [gIn, g, triangleAreaCountIn_two]

/-- The area of a triangle whose vertices are pairwise orthogonal vectors with lengths
$r_1, r_2, r_3$ satisfies $4 A^2 = r_1^2 r_2^2 + r_1^2 r_3^2 + r_2^2 r_3^2$. -/
@[category test, AMS 52]
theorem heronArea_of_orthogonal {d : ℕ} {a b c : EuclideanSpace ℝ (Fin d)}
    (hab : inner ℝ a b = 0) (hac : inner ℝ a c = 0) (hbc : inner ℝ b c = 0) :
    4 * heronArea a b c ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 + ‖a‖ ^ 2 * ‖c‖ ^ 2 + ‖b‖ ^ 2 * ‖c‖ ^ 2 := by
  have hdist : ∀ x y : EuclideanSpace ℝ (Fin d), inner ℝ x y = 0 →
      dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    intro x y hxy
    rw [dist_eq_norm, norm_sub_sq_real, hxy]
    ring
  have h1 := hdist a b hab
  have h2 := hdist b c hbc
  have h3 := hdist c a (by rw [real_inner_comm]; exact hac)
  have hD : 2 * (dist a b ^ 2 * dist b c ^ 2 + dist b c ^ 2 * dist c a ^ 2 +
      dist c a ^ 2 * dist a b ^ 2) - (dist a b ^ 4 + dist b c ^ 4 + dist c a ^ 4) =
      4 * (‖a‖ ^ 2 * ‖b‖ ^ 2 + ‖a‖ ^ 2 * ‖c‖ ^ 2 + ‖b‖ ^ 2 * ‖c‖ ^ 2) := by
    have e : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
    rw [e (dist a b), e (dist b c), e (dist c a), h1, h2, h3]
    ring
  unfold heronArea
  rw [div_pow, hD, Real.sq_sqrt (by positivity)]
  ring

/-- In dimension one every triangle is degenerate, so its area is zero. -/
@[category test, AMS 52]
theorem heronArea_dim_one (p q r : EuclideanSpace ℝ (Fin 1)) : heronArea p q r = 0 := by
  have hd : ∀ x y : EuclideanSpace ℝ (Fin 1), dist x y ^ 2 = (x 0 - y 0) ^ 2 := by
    intro x y
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    simp [Real.dist_eq, sq_abs]
  have e : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
  unfold heronArea
  rw [e (dist p q), e (dist q r), e (dist r p), hd, hd, hd]
  have : 2 * ((p 0 - q 0) ^ 2 * (q 0 - r 0) ^ 2 + (q 0 - r 0) ^ 2 * (r 0 - p 0) ^ 2 +
      (r 0 - p 0) ^ 2 * (p 0 - q 0) ^ 2) - (((p 0 - q 0) ^ 2) ^ 2 + ((q 0 - r 0) ^ 2) ^ 2 +
      ((r 0 - p 0) ^ 2) ^ 2) = 0 := by ring
  rw [this]
  simp

/-- A set of points on a line determines no triangle of positive area. -/
@[category test, AMS 52]
theorem erdos_1086.test_dim_one (P : Finset (EuclideanSpace ℝ (Fin 1))) {a : ℝ} (ha : 0 < a) :
    triangleAreaCountIn 1 P a = 0 := by
  classical
  unfold triangleAreaCountIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro T - ⟨p, q, r, -, h⟩
  rw [heronArea_dim_one] at h
  exact ha.ne h

/-- The right triangle with legs $3$ and $4$ has area $6$. -/
@[category test, AMS 52]
theorem heronArea_three_four_five :
    heronArea (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[3, 0] !₂[0, 4] = 6 := by
  have hd : ∀ x y : EuclideanSpace ℝ (Fin 2),
      dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    intro x y
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have e : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
  unfold heronArea
  rw [e (dist _ _), e (dist _ _), e (dist _ _), hd, hd, hd]
  norm_num

/-- The same triangle, placed in the first two coordinates of $\mathbb{R}^6$, has area $6$. -/
@[category test, AMS 52]
theorem heronArea_three_four_five_dim_six :
    heronArea (!₂[0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 6)) !₂[3, 0, 0, 0, 0, 0]
      !₂[0, 4, 0, 0, 0, 0] = 6 := by
  have hd : ∀ x y : EuclideanSpace ℝ (Fin 6), dist x y ^ 2 = ∑ i, (x i - y i) ^ 2 := by
    intro x y
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    simp [Real.dist_eq, sq_abs]
  have e : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
  unfold heronArea
  rw [e (dist _ _), e (dist _ _), e (dist _ _), hd, hd, hd]
  simp [Fin.sum_univ_succ]
  norm_num

/--
For triangles in $\mathbb{R}^6$, the maximum number of triangles of a common positive area
determined by $n$ points satisfies
$$g^2_6(n) = \left(\frac{1}{27} + o(1)\right)n^3.$$
This is the six-dimensional triangle case of the conjecture of Erdős and Purdy [ErPu71, p. 248,
first conjectural display]. The lower example uses Oppenheim’s observation on Lenz’s construction.
-/
@[category research solved, AMS 52, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000174"]
theorem erdos_1086.variants.erdos_purdy_six :
    ∃ o : ℕ → ℝ, o =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ᶠ n in atTop, (gIn 6 n : ℝ) = ((1 / 27 : ℝ) + o n) * (n : ℝ) ^ 3 := by
  sorry

/-- The unsigned volume of a tetrahedron with base vertex `p` and three other vertices `q`,
computed from the Gram determinant of its three edge vectors at `p`. -/
noncomputable def tetraVolume {d : ℕ} (p : Fin d → ℝ) (q : Fin 3 → Fin d → ℝ) : ℝ :=
  Real.sqrt (Matrix.det (fun i l : Fin 3 => ∑ a : Fin d, (q i a - p a) * (q l a - p a))) / 6

open scoped Classical in
/-- The number of unordered four-element subsets of `P` spanning volume `V`. -/
noncomputable def tetraVolumeCount {d : ℕ} (P : Finset (Fin d → ℝ)) (V : ℝ) : ℕ :=
  ((P.powersetCard 4).filter fun T => ∃ p q,
    T = insert p (Finset.univ.image q) ∧ tetraVolume p q = V).card

/-- Maximum count over sets of `n` points in $\mathbb{R}^d$ and common positive volumes. -/
noncomputable def tetraMaximum (d n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (P : Finset (Fin d → ℝ)) (V : ℝ),
    P.card = n ∧ 0 < V ∧ tetraVolumeCount P V = m}

/-- The tetrahedron on the origin and the standard basis has volume $1/6$. -/
@[category test, AMS 52]
theorem erdos_1086.test_tetraVolume_basis :
    tetraVolume (0 : Fin 3 → ℝ) ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] = 1 / 6 := by
  unfold tetraVolume
  erw [Matrix.det_fin_three]
  simp only [
    show (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℝ) 0 = ![1, 0, 0] from rfl,
    show (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℝ) 1 = ![0, 1, 0] from rfl,
    show (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℝ) 2 = ![0, 0, 1] from rfl]
  norm_num [Fin.sum_univ_succ]

/-- Four distinct coplanar points have zero volume in this example. -/
@[category test, AMS 52]
theorem erdos_1086.test_tetraVolume_square :
    tetraVolume (0 : Fin 3 → ℝ) ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]] = 0 := by
  unfold tetraVolume
  erw [Matrix.det_fin_three]
  simp only [
    show (![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]] : Fin 3 → Fin 3 → ℝ) 0 = ![1, 0, 0] from rfl,
    show (![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]] : Fin 3 → Fin 3 → ℝ) 1 = ![0, 1, 0] from rfl,
    show (![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]] : Fin 3 → Fin 3 → ℝ) 2 = ![1, 1, 0] from rfl]
  norm_num [Fin.sum_univ_succ]

open scoped Classical in
/-- A four-point set contributing at volume $V$ is counted once. -/
@[category API, AMS 52]
theorem tetraVolumeCount_four {d : ℕ} (P : Finset (Fin d → ℝ)) (h : P.card = 4)
    (p : Fin d → ℝ) (q : Fin 3 → Fin d → ℝ)
    (hp : P = insert p (Finset.univ.image q)) :
    tetraVolumeCount P (tetraVolume p q) = 1 := by
  classical
  have one : P.powersetCard 4 = {P} := h ▸ Finset.powersetCard_self P
  unfold tetraVolumeCount
  rw [one, Finset.filter_singleton]
  rw [ite_eq_left ⟨p, q, hp, rfl⟩, Finset.card_singleton]

/-- The count at a positive volume is bounded by the extremal function. -/
@[category API, AMS 52]
theorem tetraVolumeCount_le_maximum {d : ℕ} (P : Finset (Fin d → ℝ)) {V : ℝ}
    (hV : 0 < V) : tetraVolumeCount P V ≤ tetraMaximum d P.card := by
  classical
  refine le_csSup ⟨P.card.choose 4, ?_⟩ ⟨P, V, rfl, hV, rfl⟩
  rintro m ⟨Q, W, hQ, _, rfl⟩
  rw [← hQ]
  exact (Finset.card_filter_le _ _).trans (Finset.card_powersetCard 4 Q).le

open scoped Topology in
/-- In eight dimensions the maximum number of tetrahedra of a common positive volume
determined by $n$ points is asymptotic to $n^4/256$. This is the $k = 3$ case of the first
conjectural display on p. 248 of [ErPu71]. The lower example uses Oppenheim’s observation on Lenz’s
construction. -/
@[category research solved, AMS 52, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000174"]
theorem erdos_1086.variants.tetrahedra_eight :
    Tendsto (fun n : ℕ => (tetraMaximum 8 n : ℝ) / (n : ℝ) ^ 4) atTop (𝓝 (1 / 256)) := by
  sorry

end Erdos1086
