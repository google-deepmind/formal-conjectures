/-
Copyright 2025 The Formal Conjectures Authors.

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
# Goldbach's conjecture

*References:*
- [Landau Problems Wikipedia Page](https://en.wikipedia.org/wiki/Landau%27s_problems#Twin_prime_conjecture)
- [Goldbach's Conjecture Wikipedia Page](https://en.wikipedia.org/wiki/Goldbach%27s_conjecture)
- [HaLi23] Hardy, G. H. and Littlewood, J. E. (1923). *Some problems of 'Partitio numerorum'; III:
  On the expression of a number as a sum of primes*. Acta Mathematica, 44, 1–70.
- [HaLi24] Hardy, G. H. and Littlewood, J. E. (1924). *Some problems of 'Partitio numerorum' (V):
  A further contribution to the study of Goldbach's problem*. Proceedings of the London Mathematical
  Society, s2-22(1), 46–56.
- [MoVa75] Montgomery, H. L. and Vaughan, R. C. (1975). *The exceptional set in Goldbach's
  problem*. Acta Arithmetica, 27, 353–370.
- [PePi93] Perelli, A. and Pintz, J. (1993). *On the exceptional set for Goldbach's problem in
  short intervals*. Journal of the London Mathematical Society, s2-47(1), 41–49.
- [Ma08] Matomäki, K. (2008). *On the exceptional set in Goldbach's problem in short intervals*.
  Monatshefte für Mathematik, 155(2), 167–189.
- [GuMa24] Guth, L. and Maynard, J. (2024). *New large value estimates for Dirichlet polynomials*.
  arXiv:2405.20552.
-/

@[expose] public section

open Asymptotics Filter

namespace GoldbachConjecture

/--
Every even integer greater than $2$ can be written as the sum of two primes.
-/
@[category research open, AMS 11]
theorem goldbach :
    ∀ n : ℕ, 2 < n → Even n → ∃ p q, Prime p ∧ Prime q ∧ n = p + q := by
  sorry

/--
**Extended Goldbach conjecture** (Hardy–Littlewood Conjecture A [HaLi23]): as $m \to \infty$,
the number $N_2(2m)$ of ordered representations of $2m$ as a sum of two primes $p + q = 2m$
satisfies
$$
  N_2(2m) \sim 2 C_2 \left(\prod_{\substack{p \mid 2m \\ p \ge 3}} \frac{p - 1}{p - 2}\right)
    \frac{2m}{(\log (2m))^2},
$$
where $p$ ranges over odd prime divisors of $2m$ and
$C_2 = \prod_{p \ge 3} \left(1 - \frac{1}{(p - 1)^2}\right)$ is the twin prime constant.
-/
@[category research open, AMS 11]
theorem extended_goldbach :
    let C₂ : ℝ := ∏' p : { p : ℕ // p.Prime ∧ 3 ≤ p }, (1 - 1 / ((p : ℝ) - 1) ^ 2)
    (fun m : ℕ =>
      (((Finset.Icc 2 (2 * m - 2)).filter fun p => p.Prime ∧ (2 * m - p).Prime).card : ℝ))
      ~[atTop] fun m : ℕ =>
        2 * C₂ * (∏ p ∈ (2 * m).primeFactors.filter (3 ≤ ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (2 * (m : ℝ)) / Real.log (2 * (m : ℝ)) ^ 2 := by
  sorry

open Classical in
/-- The finite exceptional set of even integers in $(2, X]$ that are not a sum of two primes. -/
noncomputable def goldbachExceptionalSet (X : ℕ) : Finset ℕ :=
  (Finset.Ioc 2 X).filter fun n => Even n ∧ ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q

open Classical in
/-- The finite exceptional set of even integers in the short interval $(X, X + H]$ greater than $2$
that are not a sum of two primes. -/
noncomputable def goldbachShortExceptionalSet (X H : ℕ) : Finset ℕ :=
  (Finset.Ioc X (X + H)).filter fun n =>
    2 < n ∧ Even n ∧ ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q

/-- The localized $m$-fold circle-method transfer exponent $\frac{1 - 1 / c}{m}$ expressing short-
interval prime and Goldbach window thresholds in terms of a zero-density supremum $c > 1$. -/
noncomputable def shortWindowTransferExponent (m : ℕ) (c : ℝ) : ℝ :=
  (1 - 1 / c) / (m : ℝ)

/-- Every short-interval Goldbach exception in $(X, X + H]$ belongs to the global exceptional set
up to $X + H$. -/
@[category API, AMS 11]
theorem goldbachShortExceptionalSet_subset (X H : ℕ) :
    goldbachShortExceptionalSet X H ⊆ goldbachExceptionalSet (X + H) := by
  intro n hn
  simp only [goldbachShortExceptionalSet, goldbachExceptionalSet, Finset.mem_filter,
    Finset.mem_Ioc] at hn ⊢
  exact ⟨⟨hn.2.1, hn.1.2⟩, hn.2.2.1, hn.2.2.2⟩

/-- The short-interval exceptional count is bounded above by the global exceptional count at
$X + H$. -/
@[category API, AMS 11]
theorem card_goldbachShortExceptionalSet_le (X H : ℕ) :
    (goldbachShortExceptionalSet X H).card ≤ (goldbachExceptionalSet (X + H)).card :=
  Finset.card_le_card (goldbachShortExceptionalSet_subset X H)

/-- Binary Goldbach holds if and only if the global exceptional set up to $X$ is empty for all
$X \in \mathbb{N}$. -/
@[category test, AMS 11]
theorem goldbach_iff_exceptionalSet_empty :
    type_of% goldbach ↔ ∀ X : ℕ, goldbachExceptionalSet X = ∅ := by
  constructor
  · intro h X
    rw [Finset.eq_empty_iff_forall_notMem]
    intro n hn
    simp only [goldbachExceptionalSet, Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨p, q, hp, hq, hsum⟩ := h n hn.1.1 hn.2.1
    exact hn.2.2 ⟨p, q, Nat.prime_iff.mpr hp, Nat.prime_iff.mpr hq, hsum⟩
  · intro h n hn2 hneven
    have hmem : n ∉ goldbachExceptionalSet n := by simp [h n]
    simp only [goldbachExceptionalSet, Finset.mem_filter, Finset.mem_Ioc, hn2, le_rfl,
      hneven, true_and, not_not] at hmem
    obtain ⟨p, q, hp, hq, hsum⟩ := hmem
    exact ⟨p, q, Nat.prime_iff.mp hp, Nat.prime_iff.mp hq, hsum⟩

/-- Binary Goldbach holds if and only if every short-interval exceptional set $(X, X + H]$ is
empty. -/
@[category test, AMS 11]
theorem goldbach_iff_shortExceptionalSet_empty :
    type_of% goldbach ↔ ∀ X H : ℕ, goldbachShortExceptionalSet X H = ∅ := by
  rw [goldbach_iff_exceptionalSet_empty]
  constructor
  · intro h X H
    exact Finset.subset_empty.mp ((goldbachShortExceptionalSet_subset X H).trans (h (X + H)).le)
  · intro h X
    have h0 := h 2 X
    rw [Finset.eq_empty_iff_forall_notMem] at h0 ⊢
    intro n hn
    apply h0 n
    simp only [goldbachExceptionalSet, goldbachShortExceptionalSet, Finset.mem_filter,
      Finset.mem_Ioc] at hn ⊢
    exact ⟨⟨hn.1.1, by omega⟩, hn.1.1, hn.2.1, hn.2.2⟩

/--
**Short-interval Goldbach exceptional-set conjecture**: for every exponent $0 < \theta \le 1$,
almost all even integers in $(X, X + X^\theta]$ are sums of two primes, in the sense that
$|(X, X + \lfloor X^\theta \rfloor] \cap \mathcal{E}| = o(X^\theta)$ as $X \to \infty$.
-/
@[category research open, AMS 11]
theorem goldbach_short_interval_exceptional_little_o (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (fun X : ℕ => ((goldbachShortExceptionalSet X ⌊(X : ℝ) ^ θ⌋₊).card : ℝ))
      =o[atTop] fun X : ℕ => (X : ℝ) ^ θ := by
  sorry

/--
**Montgomery–Vaughan theorem** ([MoVa75], Theorem 1): there exists an absolute constant
$\delta > 0$ such that the number $E(X)$ of even integers up to $X$ not representable as the sum
of two primes satisfies $E(X) = O(X^{1 - \delta})$.
-/
@[category research solved, AMS 11]
theorem montgomery_vaughan_exceptional_set :
    ∃ δ : ℝ, 0 < δ ∧
      (fun X : ℕ => ((goldbachExceptionalSet X).card : ℝ))
        =O[atTop] fun X : ℕ => (X : ℝ) ^ (1 - δ) := by
  sorry

/--
**Hardy–Littlewood conditional exceptional-set theorem** ([HaLi24], Theorem 2): assuming that all
zeros of Dirichlet $L$-functions in the open critical strip $0 < \operatorname{Re}(s) < 1$ lie on
$\operatorname{Re}(s) = \frac{1}{2}$, for every $\varepsilon > 0$ the global Goldbach exceptional
set satisfies $E(X) = O(X^{1 / 2 + \varepsilon})$.
-/
@[category research solved, AMS 11]
theorem hardy_littlewood_grh_exceptional_set
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    (ε : ℝ) (hε : 0 < ε) :
    (fun X : ℕ => ((goldbachExceptionalSet X).card : ℝ))
      =O[atTop] fun X : ℕ => (X : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  sorry

/--
**Perelli–Pintz short-interval Goldbach theorem** ([PePi93], Theorem 1): for every
$\frac{7}{36} < \theta \le 1$ and every $A > 0$, the number of even integers in
$(X, X + \lfloor X^\theta \rfloor]$ not representable as a sum of two primes is
$O(X^\theta (\log X)^{-A})$.
-/
@[category research solved, AMS 11]
theorem perelli_pintz_short_interval_goldbach
    (θ : ℝ) (hθ0 : 7 / 36 < θ) (hθ1 : θ ≤ 1) (A : ℝ) (hA : 0 < A) :
    (fun X : ℕ => ((goldbachShortExceptionalSet X ⌊(X : ℝ) ^ θ⌋₊).card : ℝ))
      =O[atTop] fun X : ℕ => (X : ℝ) ^ θ * (Real.log (X : ℝ)) ^ (-A) := by
  sorry

/--
**Matomäki power-saving short-interval Goldbach theorem** ([Ma08], Theorem 1): for every
$\frac{1}{5} < \theta \le 1$, there exists $\delta > 0$ such that the number of even integers in
$(X, X + \lfloor X^\theta \rfloor]$ not representable as a sum of two primes is
$O(X^{\theta - \delta})$.
-/
@[category research solved, AMS 11]
theorem matomaki_short_interval_goldbach (θ : ℝ) (hθ0 : 1 / 5 < θ) (hθ1 : θ ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧
      (fun X : ℕ => ((goldbachShortExceptionalSet X ⌊(X : ℝ) ^ θ⌋₊).card : ℝ))
        =O[atTop] fun X : ℕ => (X : ℝ) ^ (θ - δ) := by
  sorry

/-- Matomäki's power-saving estimate implies the short-interval $o(X^\theta)$ conjecture for every
$\frac{1}{5} < \theta \le 1$. -/
@[category test, AMS 11]
theorem short_interval_little_o_of_matomaki
    (hMat : type_of% matomaki_short_interval_goldbach)
    (θ : ℝ) (hθ0 : 1 / 5 < θ) (hθ1 : θ ≤ 1) :
    type_of% (goldbach_short_interval_exceptional_little_o θ (by linarith) hθ1) := by
  obtain ⟨δ, hδ, hO⟩ := hMat θ hθ0 hθ1
  refine hO.trans_isLittleO ?_
  rw [isLittleO_iff_tendsto']
  · have hlim : Tendsto (fun X : ℕ => ((X : ℝ) ^ (-δ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
    refine hlim.congr' ?_
    filter_upwards [ eventually_gt_atTop 0 ] with X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    rw [div_eq_mul_inv, ← Real.rpow_neg hXpos.le, ← Real.rpow_add hXpos]
    ring_nf
  · filter_upwards [ eventually_gt_atTop 0 ] with X hX hpow
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    exact absurd hpow (Real.rpow_pos_of_pos hXpos θ).ne'

/-- Combining Ingham's zero-density bound $\frac{3}{2 - \sigma}$ with Guth and Maynard's bound
$\frac{15}{3 + 5\sigma}$ ([GuMa24], Theorem 1.2) caps the zero-density envelope on $[1/2, 1]$
by $\frac{30}{13}$ (attained at $\sigma = \frac{7}{10}$), lowering the $3$-fold localized transfer
exponent $\frac{1 - 1/c}{3}$ from $\frac{7}{36}$ ($c = \frac{12}{5}$) to
$\frac{17}{90} < \frac{7}{36}$ and $1 - \frac{2}{c}$ from $\frac{1}{6}$ to $\frac{2}{15}$, while
arbitrary caps $M > 1$ collapse the infimal threshold to $0$. -/
@[category textbook, AMS 11]
theorem ingham_guth_maynard_short_window_crossover :
    (∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → min (3 / (2 - σ)) (15 / (3 + 5 * σ)) ≤ 30 / 13) ∧
    ((3 : ℝ) / (2 - 7 / 10) = 30 / 13 ∧ (15 : ℝ) / (3 + 5 * (7 / 10)) = 30 / 13) ∧
    (shortWindowTransferExponent 3 (12 / 5) = 7 / 36 ∧
      shortWindowTransferExponent 3 (30 / 13) = 17 / 90 ∧ (17 : ℝ) / 90 < 7 / 36) ∧
    (1 - 2 / (12 / 5 : ℝ) = 1 / 6 ∧ 1 - 2 / (30 / 13 : ℝ) = 2 / 15 ∧ (2 : ℝ) / 15 < 1 / 6) ∧
    (∀ θ : ℝ, ∀ m : ℕ, 0 ≤ θ → 1 ≤ m →
      (∀ M : ℝ, 1 < M → θ ≤ shortWindowTransferExponent m M) → θ = 0) := by
  refine ⟨?_, ⟨by norm_num, by norm_num⟩, ?_, by norm_num, ?_⟩
  · intro σ _ _
    rcases le_total σ (7 / 10 : ℝ) with hleft | hright
    · refine (min_le_left _ _).trans ?_
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    · refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
  · unfold shortWindowTransferExponent
    norm_num
  · intro θ m hθ hm htr
    apply le_antisymm _ hθ
    by_contra hnonpos
    have hpos : 0 < θ := lt_of_not_ge hnonpos
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    let δ : ℝ := min (1 / 2) ((m : ℝ) * θ / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hM : 1 < 1 / (1 - δ) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have hb := htr (1 / (1 - δ)) hM
    unfold shortWindowTransferExponent at hb
    rw [one_div_one_div (1 - δ)] at hb
    have hsimpl : (1 - (1 - δ)) / (m : ℝ) = δ / (m : ℝ) := by ring
    rw [hsimpl] at hb
    have hdiv_le : δ / (m : ℝ) ≤ θ / 2 := by
      rw [div_le_iff₀ hm_pos]
      linarith [min_le_right (1 / 2 : ℝ) ((m : ℝ) * θ / 2)]
    linarith

/-- Under the Generalized Riemann Hypothesis in the open critical strip, no Dirichlet $L$-function
$L(s, \chi)$ admits an exceptional real Landau–Siegel zero $\beta \in (1 - c / \log q, 1)$ once
$2 c < \log q$. -/
@[category textbook, AMS 11]
theorem dirichlet_grh_excludes_siegel_zeros
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    {c β : ℝ} (hc : 0 < c) (hlog : 2 * c < Real.log (q : ℝ))
    (hβ_low : 1 - c / Real.log (q : ℝ) < β) (hβ_high : β < 1) :
    χ.LFunction (β : ℂ) ≠ 0 := by
  intro hzero
  have hlog_pos : 0 < Real.log (q : ℝ) := by linarith
  have hdiv : c / Real.log (q : ℝ) < 1 / 2 := by
    rw [div_lt_iff₀ hlog_pos]
    linarith
  have hre_pos : 0 < ((β : ℂ)).re := by simp; linarith
  have hre_lt1 : ((β : ℂ)).re < 1 := by simp; linarith
  have half := hGRH q χ (β : ℂ) hre_pos hre_lt1 hzero
  simp at half
  linarith

end GoldbachConjecture

namespace TernaryGoldbachConjecture

/--
Every odd integer greater than $5$ can be written as the sum of three primes,
with repetitions allowed.

[Harald Helfgott](https://arxiv.org/abs/1312.7748) proved the theorem.
Elliot Glazer formalized it in Lean using a different argument.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000074&version=1"]
theorem ternaryGoldbach (n : ℕ) (hn : 5 < n) (hn_odd : Odd n) :
    ∃ p q r, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ n = p + q + r := by
  sorry

/-- The binary conjecture implies the ternary one by removing the prime 3.
The least admissible odd input is 7, leaving the even number 4. -/
@[category test, AMS 11]
theorem ternaryGoldbach_of_goldbach
    (h : ∀ n : ℕ, 2 < n → Even n → ∃ p q, Prime p ∧ Prime q ∧ n = p + q)
    (n : ℕ) (hn : 5 < n) (hn_odd : Odd n) :
    ∃ p q r, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ n = p + q + r := by
  obtain ⟨k, hk⟩ := hn_odd
  obtain ⟨p, q, hp, hq, he⟩ := h (n - 3) (by omega) ⟨k - 1, by omega⟩
  exact ⟨p, q, 3, Nat.prime_iff.mpr hp, Nat.prime_iff.mpr hq, by decide, by omega⟩

/-- For odd inputs the lower bound is sharp. Three primes have sum at least six,
so the exceptional inputs $3$ and $5$ in the at-most-three version cannot use three terms. -/
@[category test, AMS 11]
theorem ternaryGoldbach_iff_multiset :
    (∀ n : ℕ, 5 < n → Odd n →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n = p + q + r) ↔
    ∀ n : ℕ, Odd n → (5 < n ↔
      ∃ s : Multiset ℕ, s.card = 3 ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = n) := by
  constructor
  · intro h n hn_odd
    constructor
    · intro h5
      obtain ⟨p, q, r, hp, hq, hr, he⟩ := h n h5 hn_odd
      refine ⟨{p, q, r}, by simp, ?_, by simpa [add_assoc] using he.symm⟩
      intro t ht
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · rintro ⟨s, hc, hp, rfl⟩
      have hmin := Multiset.card_nsmul_le_sum (s := s) (a := 2) fun p h ↦ (hp p h).two_le
      rw [hc] at hmin
      exact lt_of_lt_of_le (by decide : 5 < (3 : ℕ) • (2 : ℕ)) hmin
  · intro h n hn hn_odd
    obtain ⟨s, hc, hp, hs⟩ := (h n hn_odd).mp hn
    obtain ⟨p, q, r, rfl⟩ := Multiset.card_eq_three.mp hc
    exact ⟨p, q, r, hp p (by simp), hp q (by simp), hp r (by simp),
      by simpa [add_assoc] using hs.symm⟩

/-- The ternary statement gives the at-most-three-primes formulation for every
odd natural number greater than one. The exceptional inputs 3 and 5 are prime. -/
@[category test, AMS 11]
theorem atMostThreePrimes_of_ternaryGoldbach
    (h : ∀ n : ℕ, 5 < n → Odd n →
      ∃ p q r, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ n = p + q + r)
    (n : ℕ) (hn : 1 < n) (hn_odd : Odd n) :
    ∃ s : Multiset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = n := by
  by_cases h5 : 5 < n
  · obtain ⟨s, hc, hp, hs⟩ := (ternaryGoldbach_iff_multiset.mp h n hn_odd).mp h5
    exact ⟨s, hc.le, hp, hs⟩
  · obtain ⟨k, hk⟩ := hn_odd
    have hp : Nat.Prime n := by
      have : n = 3 ∨ n = 5 := by omega
      rcases this with rfl | rfl <;> decide
    exact ⟨{n}, by simp, by simpa using hp, by simp⟩

end TernaryGoldbachConjecture
