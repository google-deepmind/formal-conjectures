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
# The Bárány–Larman colored Tverberg conjecture (1992)

Let $d, r \ge 1$. Given $d + 1$ color classes of $r$ points each in $\mathbb{R}^d$, the
Bárány–Larman conjecture asserts that the points can be partitioned into $r$ rainbow
$(d + 1)$-tuples, each containing one point of every color, whose convex hulls have a
common point.

Bárány and Larman proved the cases $d = 1$ and $d = 2$, and recorded Lovász's proof of
the case $r = 2$. Blagojević, Matschke, and Ziegler proved the conjecture when $r + 1$ is
prime. Soberón proved the topological form when $r$ is prime, which implies the affine
conjecture for prime $r$. The general case remains open, including composite $r$ for which
$r + 1$ is also composite. The first open case is $r = 8$, $d = 3$.

*References:*
* I. Bárány and D. G. Larman, *A colored version of Tverberg's theorem*,
  J. London Math. Soc. (2) **45** (1992), 314–320.
  [doi:10.1112/jlms/s2-45.2.314](https://doi.org/10.1112/jlms/s2-45.2.314)
* P. V. M. Blagojević, B. Matschke, and G. M. Ziegler,
  *Optimal bounds for the colored Tverberg problem*,
  J. Eur. Math. Soc. **17** (2015), 739–754.
  [doi:10.4171/JEMS/516](https://doi.org/10.4171/JEMS/516)
* P. Soberón, *The topological Bárány–Larman conjecture for prime numbers*,
  [arXiv:2609.37876](https://arxiv.org/abs/2609.37876) (2026).
-/

@[expose] public section

namespace BaranyLarmanColoredTverbergConjecture

/-- A colored point configuration `C` has a **colored Tverberg partition** if the color
classes can be permuted so that the $r$ rainbow sets
$\{C_c(\sigma_c(j)) : c \in \{0,\ldots,d\}\}$ have convex hulls with a common point. -/
def HasColoredTverbergPartition {d r : ℕ}
    (C : Fin (d + 1) → Fin r → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (σ : Fin (d + 1) → Equiv.Perm (Fin r)) (x : EuclideanSpace ℝ (Fin d)),
    ∀ j : Fin r, x ∈ convexHull ℝ (Set.range (fun c : Fin (d + 1) => C c (σ c j)))

/--
**The Bárány–Larman colored Tverberg conjecture (1992).**

Let $d, r \ge 1$. For any $d + 1$ color classes of $r$ points each in $\mathbb{R}^d$, there
is a partition of the points into $r$ rainbow sets whose convex hulls intersect.
-/
@[category research open, AMS 52]
theorem barany_larman_colored_tverberg_conjecture {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (C : Fin (d + 1) → Fin r → EuclideanSpace ℝ (Fin d)) :
    HasColoredTverbergPartition C := by
  sorry

/-- If $r = 1$, the unique rainbow set already contains a common point of the convex hulls. -/
@[category test, AMS 52]
theorem hasColoredTverbergPartition_one {d : ℕ}
    (C : Fin (d + 1) → Fin 1 → EuclideanSpace ℝ (Fin d)) :
    HasColoredTverbergPartition C := by
  refine ⟨fun _ => Equiv.refl _, C 0 0, fun j => ?_⟩
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  exact subset_convexHull ℝ _ ⟨0, rfl⟩

/-- If every point equals a fixed point $p$, then $p$ lies in every rainbow convex hull. -/
@[category test, AMS 52]
theorem hasColoredTverbergPartition_const {d r : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    HasColoredTverbergPartition (d := d) (r := r) (fun _ _ => p) := by
  refine ⟨fun _ => Equiv.refl _, p, fun _ => ?_⟩
  have hrange : Set.range (fun _ : Fin (d + 1) => p) = {p} := by
    ext q
    constructor
    · rintro ⟨_, rfl⟩
      simp
    · intro hq
      exact ⟨0, hq.symm⟩
  rw [hrange, convexHull_singleton]
  simp

/-- In dimension $0$ the ambient space is a singleton, so every configuration has a colored
Tverberg partition. -/
@[category test, AMS 52]
theorem hasColoredTverbergPartition_dim_zero {r : ℕ}
    (C : Fin 1 → Fin r → EuclideanSpace ℝ (Fin 0)) :
    HasColoredTverbergPartition C := by
  refine ⟨fun _ => Equiv.refl _, 0, fun j => ?_⟩
  have hmem : C 0 j ∈ Set.range (fun c : Fin 1 => C c j) := ⟨0, rfl⟩
  have hx : (0 : EuclideanSpace ℝ (Fin 0)) = C 0 j := Subsingleton.elim _ _
  rw [hx]
  exact subset_convexHull ℝ _ hmem

/-- Two points of $\mathbb{R}^1$ are equal when their unique coordinates agree. -/
@[category API, AMS 52]
lemma eq_of_coord_fin_one {p q : EuclideanSpace ℝ (Fin 1)} (h : p 0 = q 0) : p = q := by
  ext i
  fin_cases i
  exact h

/-- A point of $\mathbb{R}^1$ lies in the convex hull of two points when its coordinate lies
between the two endpoint coordinates. -/
@[category API, AMS 52]
lemma mem_convexHull_pair_of_coord {a b x : EuclideanSpace ℝ (Fin 1)}
    (hmin : min (a 0) (b 0) ≤ x 0) (hmax : x 0 ≤ max (a 0) (b 0)) :
    x ∈ convexHull ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 1))) := by
  let f : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0
  have himage : f '' ({a, b} : Set (EuclideanSpace ℝ (Fin 1))) = {a 0, b 0} := by
    simp [f]
  have hx : x 0 ∈ convexHull ℝ (f '' ({a, b} : Set (EuclideanSpace ℝ (Fin 1)))) := by
    rw [himage, convexHull_pair, segment_eq_Icc']
    exact ⟨hmin, hmax⟩
  rw [← LinearMap.image_convexHull] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  have hyx' : y = x := eq_of_coord_fin_one hyx
  rwa [hyx'] at hy

/-- If $a$ is monotone and $b$ is antitone, then every lower endpoint $\min(a_i,b_i)$ is at
most every upper endpoint $\max(a_j,b_j)$. -/
@[category API, AMS 52]
lemma min_le_max_of_monotone_antitone {r : ℕ} {a b : Fin r → ℝ}
    (ha : Monotone a) (hb : Antitone b) (i j : Fin r) :
    min (a i) (b i) ≤ max (a j) (b j) := by
  rcases le_total i j with hij | hji
  · exact (min_le_left _ _).trans ((ha hij).trans (le_max_left _ _))
  · exact (min_le_right _ _).trans ((hb hji).trans (le_max_right _ _))

/--
**The Bárány–Larman conjecture in dimension $1$.**

Sort the first color increasingly and the second color decreasingly. The resulting rainbow
intervals then have a common point, namely the supremum of their left endpoints.
-/
@[category research solved, AMS 52]
theorem hasColoredTverbergPartition_dim_one {r : ℕ} (hr : 1 ≤ r)
    (C : Fin 2 → Fin r → EuclideanSpace ℝ (Fin 1)) :
    HasColoredTverbergPartition C := by
  let σ₀ : Equiv.Perm (Fin r) := Tuple.sort fun i => (C 0 i) 0
  let σ₁ : Equiv.Perm (Fin r) := Tuple.sortDesc fun i => (C 1 i) 0
  let σ : Fin 2 → Equiv.Perm (Fin r) := ![σ₀, σ₁]
  let a : Fin r → ℝ := fun i => (C 0 (σ₀ i)) 0
  let b : Fin r → ℝ := fun i => (C 1 (σ₁ i)) 0
  have ha : Monotone a := Tuple.monotone_sort fun i => (C 0 i) 0
  have hb : Antitone b := Tuple.antitone_sortDesc fun i => (C 1 i) 0
  have hr0 : 0 < r := Nat.succ_le_iff.mp hr
  let i0 : Fin r := ⟨0, hr0⟩
  let t : ℝ := Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩ fun i => min (a i) (b i)
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t
  have hx0 : x 0 = t := by simp [x]
  refine ⟨σ, x, fun j => ?_⟩
  have hrange : Set.range (fun c : Fin 2 => C c (σ c j)) = {C 0 (σ₀ j), C 1 (σ₁ j)} := by
    ext p
    constructor
    · rintro ⟨c, rfl⟩
      fin_cases c <;> simp [σ]
    · intro hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact ⟨0, by simp [σ]⟩
      · exact ⟨1, by simp [σ]⟩
  have hmin : min (a j) (b j) ≤ t :=
    Finset.le_sup' (fun i => min (a i) (b i)) (Finset.mem_univ j)
  have hmax : t ≤ max (a j) (b j) :=
    Finset.sup'_le _ _ fun i _ => min_le_max_of_monotone_antitone ha hb i j
  rw [hrange]
  refine mem_convexHull_pair_of_coord ?_ ?_
  · simpa [hx0, a, b] using hmin
  · simpa [hx0, a, b] using hmax

end BaranyLarmanColoredTverbergConjecture
