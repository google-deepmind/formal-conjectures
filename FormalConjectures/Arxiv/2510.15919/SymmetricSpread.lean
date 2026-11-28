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
# The Fallat–Xing conjecture on the spread of symmetric matrices

Shaun M. Fallat and YongJun Xing, [*On the spread of certain normal matrices*, Conjecture 2.7](
https://doi.org/10.1080/03081087.2012.703189).

N. J. Calkin, R. M. Corless, L. Gonzalez-Vega, J. R. Sendra and J. Sendra
state the rank-two conjecture in §1 and prove it for $2 \le n \le 7$ on $[a,1]$ with $-1 < a < 1$
in §8 of [*On the maximal spread of symmetric Bohemian matrices*](https://arxiv.org/abs/2510.15919).
-/

@[expose] public section

namespace Arxiv.«2510.15919»

local notation "Mat" n:arg => Matrix (Fin n) (Fin n) ℝ

/-- The largest distance between two eigenvalues of a real symmetric matrix. -/
noncomputable def spread {n : ℕ} {A : Mat n} (hA : A.IsHermitian) : ℝ :=
  Metric.diam (Set.range hA.eigenvalues)

/-- Some rank-two symmetric matrix with endpoint entries attains the largest spread
among all real symmetric matrices of the same order with entries in the interval. -/
def HasRankTwoMaximizer (n : ℕ) (a b : ℝ) : Prop :=
  ∃ (B : Mat n) (hB : B.IsHermitian), (∀ i j, B i j = a ∨ B i j = b) ∧ B.rank = 2 ∧
    ∀ (A : Mat n) (hA : A.IsHermitian), (∀ i j, A i j ∈ Set.Icc a b) → spread hA ≤ spread hB

/-- The Fallat–Xing conjecture for a nondegenerate real interval. -/
@[category research open, AMS 15]
theorem fallat_xing (n : ℕ) (hn : 2 ≤ n) (a b : ℝ) (hab : a < b) :
    HasRankTwoMaximizer n a b := by
  sorry

/-- In order two the squared spread is the discriminant of the characteristic polynomial. -/
@[category API, AMS 15]
theorem spread_sq_two {A : Mat 2} (hA : A.IsHermitian) :
    spread hA ^ 2 = (A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1) ^ 2 := by
  have hr : Set.range hA.eigenvalues = {hA.eigenvalues 0, hA.eigenvalues 1} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact or_congr eq_comm eq_comm
  have hs : A 0 0 + A 1 1 = hA.eigenvalues 0 + hA.eigenvalues 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using hA.trace_eq_sum_eigenvalues
  have hp : A 0 0 * A 1 1 - A 0 1 * A 1 0 = hA.eigenvalues 0 * hA.eigenvalues 1 := by
    simpa [Matrix.det_fin_two, Fin.prod_univ_two] using hA.det_eq_prod_eigenvalues
  have hsym : A 1 0 = A 0 1 := by simpa using hA.apply 0 1
  rw [hsym] at hp
  rw [spread, hr, Metric.diam_pair, Real.dist_eq, sq_abs]
  nlinarith [congrArg (fun t : ℝ ↦ t ^ 2) hs]

/-- A sharp upper bound for the spread of an order-two matrix with entries in $[a,b]$. -/
@[category API, AMS 15]
theorem spread_le_two {a b : ℝ} {A : Mat 2} (hA : A.IsHermitian)
    (h : ∀ i j, A i j ∈ Set.Icc a b) :
    spread hA ≤ Real.sqrt ((b - a) ^ 2 + 4 * (max |a| |b|) ^ 2) := by
  have hd : |A 0 0 - A 1 1| ≤ b - a := abs_le.mpr
    ⟨by linarith [(h 0 0).1, (h 1 1).2], by linarith [(h 0 0).2, (h 1 1).1]⟩
  have he : |A 0 1| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [(h 0 1).1, neg_le_abs a, le_max_left |a| |b|],
     by linarith [(h 0 1).2, le_abs_self b, le_max_right |a| |b|]⟩
  apply Real.le_sqrt_of_sq_le
  rw [spread_sq_two hA]
  have hd' := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hd)).mpr hd
  have he' := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans he)).mpr he
  simp only [sq_abs] at hd' he'
  linarith

/-- Choose opposite diagonal endpoints and put the endpoint of larger modulus off the diagonal.
The resulting rank-two matrix attains the upper bound. -/
@[category API, AMS 15]
theorem exists_sharp_two {a b : ℝ} (hab : a < b) :
    ∃ (B : Mat 2) (hB : B.IsHermitian), (∀ i j, B i j = a ∨ B i j = b) ∧ B.rank = 2 ∧
      spread hB = Real.sqrt ((b - a) ^ 2 + 4 * (max |a| |b|) ^ 2) := by
  obtain ⟨m, hm, hmabs, hdet⟩ :
      ∃ m : ℝ, (m = a ∨ m = b) ∧ |m| = max |a| |b| ∧ a * b - m * m ≠ 0 := by
    by_cases h : |a| ≤ |b|
    · refine ⟨b, Or.inr rfl, (max_eq_right h).symm, ?_⟩
      have hb : b ≠ 0 := by rintro rfl; simp_all
      simpa only [mul_sub, mul_comm b a] using mul_ne_zero hb (sub_ne_zero.mpr hab.ne)
    · refine ⟨a, Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm, ?_⟩
      have ha : a ≠ 0 := by rintro rfl; simp_all
      simpa only [mul_sub] using mul_ne_zero ha (sub_ne_zero.mpr hab.ne')
  let B : Mat 2 := !![a, m; m, b]
  have hB : B.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨B, hB, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [B, hm]
  · have h : B.det ≠ 0 := by simpa [B, Matrix.det_fin_two] using hdet
    simpa using Matrix.rank_of_det_ne_zero h
  · rw [← Real.sqrt_sq (show 0 ≤ spread hB from Metric.diam_nonneg), spread_sq_two hB, ← hmabs]
    simp [B, sq_abs, sub_sq_comm a b]

/-- The Fallat–Xing conjecture holds for every nondegenerate interval in order two. -/
@[category research solved, AMS 15]
theorem fallat_xing.variants.order_two {a b : ℝ} (hab : a < b) :
    HasRankTwoMaximizer 2 a b := by
  obtain ⟨B, hB, he, hr, hs⟩ := exists_sharp_two hab
  exact ⟨B, hB, he, hr, fun A hA h ↦ hs ▸ spread_le_two hA h⟩

end Arxiv.«2510.15919»
