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
# Wirsing's Conjecture on Approximation by Algebraic Numbers

In 1961, Eduard Wirsing studied how well a real transcendental number $\xi \in \mathbb{R}$ can be
approximated by real algebraic numbers $\alpha$ of degree at most $n$, measured in terms of the
naive height $H(\alpha)$ (the maximum absolute value of the coefficients of the primitive minimal
polynomial of $\alpha$ over $\mathbb{Z}$).

For $n \ge 1$, let $w_n^*(\xi)$ denote the supremum of all real numbers $w$ for which there exist
infinitely many real algebraic numbers $\alpha$ of degree at most $n$ satisfying
$$|\xi - \alpha| \le H(\alpha)^{-w - 1}.$$
Wirsing proved that $w_n^*(\xi) \ge (n + 1)/2$ and conjectured that $w_n^*(\xi) \ge n$ for every
real transcendental number $\xi$ and every $n \ge 1$.

The case $n = 1$ follows from Dirichlet's approximation theorem (1842), and the case $n = 2$ was
proved by Davenport and Schmidt (1967). For $n \ge 3$, Wirsing's conjecture remains open; recent
progress by Poëls (2025) establishes $w_n^*(\xi) \ge \frac{1}{2 - \log 2} n \approx 0.765 n$ for
all $n \ge 2$.

*References:*
- [Wir61] E. Wirsing, *Approximation mit algebraischen Zahlen beschränkten Grades*,
  J. Reine Angew. Math. **206** (1961), 67–77.
- [DS67] H. Davenport and W. M. Schmidt, *Approximation to real numbers by quadratic irrationals*,
  Acta Arith. **13** (1967), 169–176.
- [Poe25] A. Poëls, *On approximation to a real number by algebraic numbers of bounded degree*,
  Ann. of Math. **201** (2025), no. 1, 299–344,
  [arXiv:2405.08341](https://arxiv.org/abs/2405.08341).
-/

@[expose] public section

namespace WirsingConjecture

open Polynomial

/-- An integer polynomial $P \in \mathbb{Z}[X]$ is the minimal integer polynomial of a real number
$\alpha \in \mathbb{R}$ if $P$ is irreducible in $\mathbb{Z}[X]$, has positive degree and
positive leading coefficient, and satisfies $P(\alpha) = 0$. By Gauss's lemma, any such polynomial
is primitive and uniquely determined by $\alpha$. -/
def IsMinimalIntPoly (α : ℝ) (P : ℤ[X]) : Prop :=
  Irreducible P ∧ 0 < P.natDegree ∧ 0 < P.leadingCoeff ∧ Polynomial.aeval α P = 0

/-- The supremum norm of $X - m$ for $m \in \mathbb{Z}$ is $\max(1, |m|)$. -/
@[category test, AMS 11]
theorem supNorm_X_sub_C (m : ℤ) : (X - C m : ℤ[X]).supNorm = max 1 |(m : ℝ)| := by
  have hcoeff : ∀ i : ℕ, (X - C m : ℤ[X]).coeff i =
      (if 1 = i then 1 else 0) - (if i = 0 then m else 0) := by
    intro i
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  have hc0 : (X - C m : ℤ[X]).coeff 0 = -m := by rw [hcoeff 0]; simp
  have hc1 : (X - C m : ℤ[X]).coeff 1 = 1 := by rw [hcoeff 1]; simp
  apply le_antisymm
  · obtain ⟨i, hi⟩ := Polynomial.exists_eq_supNorm (X - C m : ℤ[X])
    rw [hi]
    rcases i with _ | _ | i
    · rw [hc0]
      simp only [Int.norm_eq_abs, Int.cast_neg, abs_neg]
      exact le_max_right _ _
    · rw [hc1]
      simp only [Int.norm_eq_abs, Int.cast_one, abs_one]
      exact le_max_left _ _
    · rw [hcoeff (i + 1 + 1)]
      simp
  · refine max_le ?_ ?_
    · have := Polynomial.le_supNorm (X - C m : ℤ[X]) 1
      rw [hc1] at this
      simpa using this
    · have := Polynomial.le_supNorm (X - C m : ℤ[X]) 0
      rw [hc0] at this
      simpa [Int.norm_eq_abs] using this

/-- For every integer $m \in \mathbb{Z}$, $X - m$ is the minimal integer polynomial of $m$. -/
@[category test, AMS 11]
theorem isMinimalIntPoly_int (m : ℤ) : IsMinimalIntPoly (m : ℝ) (X - C m) := by
  have hmonic : (X - C m : ℤ[X]).Monic := Polynomial.monic_X_sub_C m
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hirr : Irreducible (Polynomial.map (Int.castRingHom ℚ) (X - C m)) := by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact Polynomial.irreducible_X_sub_C (m : ℚ)
    exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hmonic).mpr hirr
  · rw [Polynomial.natDegree_X_sub_C]; norm_num
  · rw [hmonic.leadingCoeff]; norm_num
  · simp

/-- $X^2 - 2$ is the minimal integer polynomial of $\sqrt{2}$, with degree $2$ and supremum norm
$2$. -/
@[category test, AMS 11]
theorem isMinimalIntPoly_sqrt_two :
    IsMinimalIntPoly (Real.sqrt 2) (X ^ 2 - C 2) ∧
    (X ^ 2 - C 2 : ℤ[X]).natDegree = 2 ∧
    (X ^ 2 - C 2 : ℤ[X]).supNorm = 2 := by
  have hmonic : (X ^ 2 - C 2 : ℤ[X]).Monic :=
    Polynomial.monic_X_pow_sub_C (2 : ℤ) (by norm_num)
  have hdeg : (X ^ 2 - C 2 : ℤ[X]).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (2 : ℤ))
  have hdeg' : (X ^ 2 - C 2 : ℤ[X]).degree = 2 := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]; rfl
  have hcoeff : ∀ i : ℕ, (X ^ 2 - C 2 : ℤ[X]).coeff i =
      (if i = 2 then 1 else 0) - (if i = 0 then 2 else 0) := by
    intro i
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hdeg, ?_⟩
  · have hP : (Ideal.span {(2 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr Int.prime_two
    refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hmonic.isPrimitive
    · rw [hmonic.leadingCoeff]
      exact fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
    · intro n hn
      rw [hdeg'] at hn
      have hn' : n < 2 := WithBot.coe_lt_coe.mp hn
      interval_cases n
      · rw [hcoeff 0, Ideal.mem_span_singleton]; norm_num
      · rw [hcoeff 1]; simp
    · rw [hdeg']; decide
    · rw [hcoeff 0, pow_two, Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton]
      norm_num
  · rw [hdeg]; norm_num
  · rw [hmonic.leadingCoeff]; norm_num
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    norm_num
  · have hc0 : (X ^ 2 - C 2 : ℤ[X]).coeff 0 = -2 := by rw [hcoeff 0]; simp
    have hle : ∀ i : ℕ, ‖(X ^ 2 - C 2 : ℤ[X]).coeff i‖ ≤ 2 := by
      intro i
      rw [hcoeff i]
      split_ifs <;> norm_num [Int.norm_eq_abs]
    apply le_antisymm
    · obtain ⟨i, hi⟩ := Polynomial.exists_eq_supNorm (X ^ 2 - C 2 : ℤ[X])
      rw [hi]
      exact hle i
    · have := Polynomial.le_supNorm (X ^ 2 - C 2 : ℤ[X]) 0
      rw [hc0] at this
      simpa [Int.norm_eq_abs] using this

/--
**Wirsing's Conjecture (1961):**
For every real transcendental number $\xi \in \mathbb{R}$, every integer $n \ge 3$, and every
$\varepsilon > 0$, there exist infinitely many real algebraic numbers $\alpha$ of degree at most
$n$ such that
$$|\xi - \alpha| \le H(\alpha)^{-(n + 1 - \varepsilon)},$$
where $H(\alpha)$ is the naive height of the minimal integer polynomial of $\alpha$.
(The cases $n = 1$ and $n = 2$ are theorems of Dirichlet and Davenport–Schmidt, respectively.)
-/
@[category research open, AMS 11]
theorem wirsing_conjecture {ξ : ℝ} (hξ : Transcendental ℚ ξ) {n : ℕ} (hn : 3 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    { α : ℝ | ∃ P : ℤ[X], IsMinimalIntPoly α P ∧ P.natDegree ≤ n ∧
      |ξ - α| ≤ P.supNorm ^ (-(n + 1 - ε : ℝ)) }.Infinite := by
  sorry

end WirsingConjecture
