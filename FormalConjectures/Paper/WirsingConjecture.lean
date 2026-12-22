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

/-- The naive height of an integer polynomial $P \in \mathbb{Z}[X]$ is the maximum absolute value
of its coefficients. -/
def polyHeight (P : ℤ[X]) : ℕ :=
  P.support.sup fun i => (P.coeff i).natAbs

/-- An integer polynomial $P \in \mathbb{Z}[X]$ is the minimal integer polynomial of a real number
$\alpha \in \mathbb{R}$ if $P$ is irreducible in $\mathbb{Z}[X]$, has positive degree and
positive leading coefficient, and satisfies $P(\alpha) = 0$. By Gauss's lemma, any such polynomial
is primitive and uniquely determined by $\alpha$. -/
def IsMinimalIntPoly (α : ℝ) (P : ℤ[X]) : Prop :=
  Irreducible P ∧ 0 < P.natDegree ∧ 0 < P.leadingCoeff ∧ Polynomial.aeval α P = 0

/-- Every nonzero integer polynomial has positive naive height. -/
@[category API, AMS 11]
theorem polyHeight_pos_of_ne_zero {P : ℤ[X]} (hP : P ≠ 0) : 0 < polyHeight P := by
  have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
  obtain ⟨i, hi⟩ := hne
  have hcoeff : P.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  have hpos : 0 < (P.coeff i).natAbs := Int.natAbs_pos.mpr hcoeff
  exact lt_of_lt_of_le hpos (Finset.le_sup (f := fun j => (P.coeff j).natAbs) hi)

/-- Any minimal integer polynomial has positive naive height. -/
@[category test, AMS 11]
theorem polyHeight_pos_of_isMinimalIntPoly {α : ℝ} {P : ℤ[X]} (h : IsMinimalIntPoly α P) :
    0 < polyHeight P :=
  polyHeight_pos_of_ne_zero h.1.ne_zero

/-- The naive height of $X - m$ for $m \in \mathbb{Z}$ is $\max(1, |m|)$. -/
@[category test, AMS 11]
theorem polyHeight_X_sub_C (m : ℤ) : polyHeight (X - C m) = max 1 m.natAbs := by
  have hcoeff : ∀ i : ℕ, (X - C m : ℤ[X]).coeff i =
      (if 1 = i then 1 else 0) - (if i = 0 then m else 0) := by
    intro i
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  have hsub : (X - C m : ℤ[X]).support ⊆ {0, 1} := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push Not at h
    have hc : (X - C m : ℤ[X]).coeff i = 0 := by
      rw [hcoeff i]
      simp [h.1, h.2.symm]
    exact Polynomial.mem_support_iff.mp hi hc
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    rcases Finset.mem_insert.mp (hsub hi) with rfl | hi'
    · rw [hcoeff 0]; simp
    · rcases Finset.mem_singleton.mp hi' with rfl
      rw [hcoeff 1]; simp
  · apply max_le
    · have h1 : (1 : ℕ) ∈ (X - C m : ℤ[X]).support := by
        rw [Polynomial.mem_support_iff, hcoeff 1]; norm_num
      have hle := Finset.le_sup (f := fun j => ((X - C m : ℤ[X]).coeff j).natAbs) h1
      rw [hcoeff 1] at hle
      simpa [polyHeight] using hle
    · by_cases hm : m = 0
      · simp [hm]
      · have h0 : (0 : ℕ) ∈ (X - C m : ℤ[X]).support := by
          rw [Polynomial.mem_support_iff, hcoeff 0]; simpa using hm
        have hle := Finset.le_sup (f := fun j => ((X - C m : ℤ[X]).coeff j).natAbs) h0
        rw [hcoeff 0] at hle
        simpa [polyHeight] using hle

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

/-- $X^2 - 2$ is the minimal integer polynomial of $\sqrt{2}$, with degree $2$ and naive height
$2$. -/
@[category test, AMS 11]
theorem isMinimalIntPoly_sqrt_two :
    IsMinimalIntPoly (Real.sqrt 2) (X ^ 2 - C 2) ∧
    (X ^ 2 - C 2 : ℤ[X]).natDegree = 2 ∧
    polyHeight (X ^ 2 - C 2) = 2 := by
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
  · have hsub : (X ^ 2 - C 2 : ℤ[X]).support ⊆ {0, 2} := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h
      push Not at h
      have hc : (X ^ 2 - C 2 : ℤ[X]).coeff i = 0 := by
        rw [hcoeff i]; simp [h.1, h.2]
      exact Polynomial.mem_support_iff.mp hi hc
    apply le_antisymm
    · refine Finset.sup_le fun i hi => ?_
      rcases Finset.mem_insert.mp (hsub hi) with rfl | hi'
      · rw [hcoeff 0]; norm_num
      · rcases Finset.mem_singleton.mp hi' with rfl
        rw [hcoeff 2]; norm_num
    · have h0 : (0 : ℕ) ∈ (X ^ 2 - C 2 : ℤ[X]).support := by
        rw [Polynomial.mem_support_iff, hcoeff 0]; norm_num
      have hle := Finset.le_sup (f := fun j => ((X ^ 2 - C 2 : ℤ[X]).coeff j).natAbs) h0
      rw [hcoeff 0] at hle
      simpa [polyHeight] using hle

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
      |ξ - α| ≤ (polyHeight P : ℝ) ^ (-(n + 1 - ε : ℝ)) }.Infinite := by
  sorry

end WirsingConjecture
