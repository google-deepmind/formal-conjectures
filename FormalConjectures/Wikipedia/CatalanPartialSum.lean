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
# Irreducibility of the partial sums of the Catalan generating function

The *Catalan numbers* are $C(k) = \frac{1}{k+1}\binom{2k}{k}$, beginning
$1, 1, 2, 5, 14, 42, 132, \ldots$

Zhi-Wei Sun conjectured that for every positive integer $n$, the polynomial
$$\sum_{k=0}^{n} C(k) x^k = 1 + x + 2x^2 + 5x^3 + \dots + C(n) x^n$$
is irreducible over the field of rational numbers.

*References:*
- [OEIS A000108](https://oeis.org/A000108) (comment of Zhi-Wei Sun, Mar 23 2013)
- [Wikipedia, Catalan number](https://en.wikipedia.org/wiki/Catalan_number)
-/

@[expose] public section

open Polynomial

namespace CatalanPartialSum

/-- The Catalan numbers $C(k) = \binom{2k}{k} / (k + 1)$ (OEIS A000108). -/
def catalan (k : ℕ) : ℕ := (2 * k).choose k / (k + 1)

/-- The polynomial $\sum_{k=0}^{n} C(k) x^k \in \mathbb{Q}[x]$. -/
noncomputable def catalanPartialSumPoly (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((catalan k : ℕ) : ℚ) * X ^ k

/--
**Sun's irreducibility conjecture for Catalan partial sums.** For every positive integer $n$,
the polynomial $\sum_{k=0}^{n} C(k) x^k$ is irreducible over $\mathbb{Q}$.
-/
@[category research open, AMS 11 12]
theorem sun_catalan_partial_sum_irreducible (n : ℕ) (hn : 1 ≤ n) :
    Irreducible (catalanPartialSumPoly n) := by
  sorry

/-- $C(3) = 5$. -/
@[category test, AMS 11]
theorem catalan_three : catalan 3 = 5 := by decide

/-- $C(5) = 42$. -/
@[category test, AMS 11]
theorem catalan_five : catalan 5 = 42 := by decide

/-- $\sum_{k=0}^{1} C(k) x^k = 1 + x$. -/
@[category test, AMS 11 12]
theorem catalanPartialSumPoly_one : catalanPartialSumPoly 1 = 1 + X := by
  simp [catalanPartialSumPoly, Finset.sum_range_succ, catalan]

/-- $\sum_{k=0}^{2} C(k) x^k = 1 + x + 2x^2$. -/
@[category test, AMS 11 12]
theorem catalanPartialSumPoly_two : catalanPartialSumPoly 2 = 1 + X + 2 * X ^ 2 := by
  simp [catalanPartialSumPoly, Finset.sum_range_succ, catalan]
  norm_num [Nat.choose]

/-- $\sum_{k=0}^{3} C(k) x^k = 1 + x + 2x^2 + 5x^3$. -/
@[category test, AMS 11 12]
theorem catalanPartialSumPoly_three :
    catalanPartialSumPoly 3 = 1 + X + 2 * X ^ 2 + 5 * X ^ 3 := by
  simp [catalanPartialSumPoly, Finset.sum_range_succ, catalan]
  norm_num [Nat.choose]

/-- $1 + x$ is irreducible over $\mathbb{Q}$. -/
@[category test, AMS 11 12]
theorem irreducible_catalanPartialSumPoly_one : Irreducible (catalanPartialSumPoly 1) := by
  rw [catalanPartialSumPoly_one]
  apply irreducible_of_degree_eq_one
  compute_degree!

/-- A quadratic polynomial over $\mathbb{Q}$ with no rational root is irreducible. -/
@[category API, AMS 12]
theorem irreducible_of_natDegree_eq_two {p : ℚ[X]} (hp : p.natDegree = 2)
    (hroot : ∀ x : ℚ, ¬ p.IsRoot x) : Irreducible p := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  rw [irreducible_iff_lt_natDegree_lt hp0 (fun hu => by
    have := natDegree_eq_zero_of_isUnit hu; omega)]
  intro q hq hqd hdvd
  rw [hp] at hqd
  have hq1 : q.natDegree = 1 := by
    simp only [Finset.mem_Ioc] at hqd; omega
  obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one (degree_eq_iff_natDegree_eq hq.ne_zero |>.2 hq1)
  exact hroot x (hx.dvd hdvd)

/-- A cubic polynomial over $\mathbb{Q}$ with no rational root is irreducible. -/
@[category API, AMS 12]
theorem irreducible_of_natDegree_eq_three {p : ℚ[X]} (hp : p.natDegree = 3)
    (hroot : ∀ x : ℚ, ¬ p.IsRoot x) : Irreducible p := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  rw [irreducible_iff_lt_natDegree_lt hp0 (fun hu => by
    have := natDegree_eq_zero_of_isUnit hu; omega)]
  intro q hq hqd hdvd
  rw [hp] at hqd
  have hq1 : q.natDegree = 1 := by
    simp only [Finset.mem_Ioc] at hqd; omega
  obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one (degree_eq_iff_natDegree_eq hq.ne_zero |>.2 hq1)
  exact hroot x (hx.dvd hdvd)

/-- $1 + x + 2x^2$ is irreducible over $\mathbb{Q}$: its discriminant is $1 - 8 < 0$. -/
@[category test, AMS 11 12]
theorem irreducible_catalanPartialSumPoly_two : Irreducible (catalanPartialSumPoly 2) := by
  rw [catalanPartialSumPoly_two]
  apply irreducible_of_natDegree_eq_two
  · compute_degree!
  · intro x hx
    simp only [IsRoot, eval_add, eval_one, eval_X, eval_mul, eval_pow, eval_ofNat] at hx
    nlinarith [sq_nonneg (4 * x + 1)]

/-- $\sum_{k=0}^{3} C(k) x^k = 1 + x + 2x^2 + 5x^3$ is irreducible over $\mathbb{Q}$. By the
rational root theorem, any rational root $r$, written in lowest terms, has numerator dividing $1$
and denominator dividing $5$, so $r \in \{1, -1, 1/5, -1/5\}$; none of these is a root. -/
@[category test, AMS 11 12]
theorem irreducible_catalanPartialSumPoly_three : Irreducible (catalanPartialSumPoly 3) := by
  rw [catalanPartialSumPoly_three]
  apply irreducible_of_natDegree_eq_three
  · compute_degree!
  · intro x hx
    simp only [IsRoot, eval_add, eval_one, eval_X, eval_mul, eval_pow, eval_ofNat] at hx
    set p : ℤ[X] := 1 + X + 2 * X ^ 2 + 5 * X ^ 3 with hp
    have hmap : p.map (algebraMap ℤ ℚ) = 1 + X + 2 * X ^ 2 + 5 * X ^ 3 := by
      simp [hp]
    have haeval : aeval x p = 0 := by
      rw [aeval_def, ← eval_map, hmap]
      simpa only [eval_add, eval_one, eval_X, eval_mul, eval_pow, eval_ofNat] using hx
    have hc0 : p.coeff 0 = 1 := by simp [hp, coeff_X, coeff_X_pow]
    have hnum : x.num ∣ 1 := by
      have h := num_dvd_of_is_root (A := ℤ) haeval
      rw [hc0] at h
      exact (x.isFractionRingNum.dvd_iff_dvd_left).mp h
    have hdeg : p.natDegree = 3 := by rw [hp]; compute_degree!
    have hc3 : p.coeff 3 = 5 := by
      simp [hp, coeff_X, coeff_one, coeff_X_pow, coeff_ofNat_mul]
    have hlead : p.leadingCoeff = 5 := by rw [leadingCoeff, hdeg, hc3]
    have hden : (x.den : ℤ) ∣ 5 := by
      have h := den_dvd_of_is_root (A := ℤ) haeval
      rw [hlead] at h
      have habs : (IsFractionRing.den ℤ x : ℤ).natAbs ∣ 5 := Int.natAbs_dvd_natAbs.mpr h
      rw [x.isFractionRingDen] at habs
      exact_mod_cast habs
    have ha' : x.num = 1 ∨ x.num = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hnum)
    have hb' : x.den = 1 ∨ x.den = 5 := (Nat.dvd_prime (by norm_num)).mp (by exact_mod_cast hden)
    have hxeq : x = x.num / x.den := (Rat.num_div_den x).symm
    rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;> rw [h1, h2] at hxeq <;>
      rw [hxeq] at hx <;> norm_num at hx

end CatalanPartialSum
