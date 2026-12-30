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
