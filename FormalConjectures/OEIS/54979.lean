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
# The e-Perfect Number Conjecture

For $n = \prod_i p_i^{r_i}$, the *exponential divisors* (or *e-divisors*) of $n$ are the numbers
$\prod_i p_i^{s_i}$ where $s_i \mid r_i$ for every $i$. A positive integer $n$ is *e-perfect* if the sum of
its e-divisors equals $2n$.

Straus and Subbarao (1974) proved that there are no odd e-perfect numbers, so every e-perfect number
is divisible by $4$. It is conjectured that every e-perfect number is divisible by $36$. Equivalently,
it is open whether some e-perfect number is not divisible by $3$; Fabrykowski and Subbarao (1986)
showed that any such number would exceed $10^{664}$.

*References:*
- [MathWorld: e-Perfect Number](https://mathworld.wolfram.com/e-PerfectNumber.html)
- [OEIS A054979](https://oeis.org/A054979)
- [OEIS A219016](https://oeis.org/A219016)
-/

@[expose] public section

namespace OeisA54979

/--
The exponential divisors of $n$: the divisors $d$ of $n$ with the same prime factors as $n$ such
that the exponent of each prime in $d$ divides its exponent in $n$.
-/
def eDivisors (n : ℕ) : Finset ℕ :=
  (n.divisors.filter fun d => d.primeFactors = n.primeFactors).filter fun d =>
    ∀ p ∈ n.primeFactors, d.factorization p ∣ n.factorization p

/-- A number $n$ is *e-perfect* if it is positive and the sum of its exponential divisors
equals $2n$. -/
def IsEPerfect (n : ℕ) : Prop :=
  0 < n ∧ ∑ d ∈ eDivisors n, d = 2 * n


@[category test, AMS 11]
lemma primeFactors_of_factorization {n : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (h : ∀ p, p.Prime → (n.factorization p ≠ 0 ↔ p ∈ s)) : n.primeFactors = s := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, hn⟩
    exact (h p hp).mp ((Nat.Prime.factorization_pos_of_dvd hp hn hd).ne')
  · intro hps
    have hp := hs p hps
    have hne := (h p hp).mpr hps
    refine ⟨hp, ?_, ?_⟩
    · exact Nat.dvd_of_factorization_pos hne
    · rintro rfl; simp at hne

@[category test, AMS 11]
lemma pf (n a b : ℕ) (hn : n = 2 ^ a * 3 ^ b) (ha : a ≠ 0) (hb : b ≠ 0) :
    n.primeFactors = {2, 3} := by
  subst hn
  apply primeFactors_of_factorization (by decide)
  intro p hp
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h2 : 2 = p
  · subst h2; simp [ha]
  · by_cases h3 : 3 = p
    · subst h3; simp [hb]
    · simp [h2, h3, Ne.symm h2, Ne.symm h3]

@[category test, AMS 11]
lemma pf_pow2 (n a : ℕ) (hn : n = 2 ^ a) (ha : a ≠ 0) : n.primeFactors = {2} := by
  subst hn
  apply primeFactors_of_factorization (by decide)
  intro p hp
  rw [Nat.Prime.factorization_pow Nat.prime_two]
  simp only [Finsupp.single_apply, Finset.mem_singleton]
  by_cases h2 : 2 = p
  · subst h2; simp [ha]
  · simp [h2, Ne.symm h2]

@[category test, AMS 11]
lemma pf_pow3 (n b : ℕ) (hn : n = 3 ^ b) (hb : b ≠ 0) : n.primeFactors = {3} := by
  subst hn
  apply primeFactors_of_factorization (by decide)
  intro p hp
  rw [Nat.Prime.factorization_pow Nat.prime_three]
  simp only [Finsupp.single_apply, Finset.mem_singleton]
  by_cases h3 : 3 = p
  · subst h3; simp [hb]
  · simp [h3, Ne.symm h3]

@[category test, AMS 11]
lemma fact_23 (a b p : ℕ) : (2 ^ a * 3 ^ b).factorization p =
    (if 2 = p then a else 0) + (if 3 = p then b else 0) := by
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
  simp [Finsupp.add_apply, Finsupp.single_apply]


@[category test, AMS 11]
lemma eDivisors_36 : eDivisors 36 = {6, 12, 18, 36} := by
  have hn : (36 : ℕ).primeFactors = {2, 3} := pf 36 2 2 (by norm_num) (by norm_num) (by norm_num)
  have hdiv : (36 : ℕ).divisors = {1, 2, 3, 4, 6, 9, 12, 18, 36} := by decide
  unfold eDivisors
  rw [hdiv, hn]
  have e1 : (1 : ℕ).primeFactors = ∅ := Nat.primeFactors_one
  have e2 : (2 : ℕ).primeFactors = {2} := pf_pow2 2 1 (by norm_num) (by norm_num)
  have e3 : (3 : ℕ).primeFactors = {3} := pf_pow3 3 1 (by norm_num) (by norm_num)
  have e4 : (4 : ℕ).primeFactors = {2} := pf_pow2 4 2 (by norm_num) (by norm_num)
  have e6 : (6 : ℕ).primeFactors = {2, 3} := pf 6 1 1 (by norm_num) (by norm_num) (by norm_num)
  have e9 : (9 : ℕ).primeFactors = {3} := pf_pow3 9 2 (by norm_num) (by norm_num)
  have e12 : (12 : ℕ).primeFactors = {2, 3} := pf 12 2 1 (by norm_num) (by norm_num) (by norm_num)
  have e18 : (18 : ℕ).primeFactors = {2, 3} := pf 18 1 2 (by norm_num) (by norm_num) (by norm_num)
  ext d
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hd, hpf⟩, hexp⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [e1] at hpf; exact absurd hpf (by decide)
    · rw [e2] at hpf; exact absurd hpf (by decide)
    · rw [e3] at hpf; exact absurd hpf (by decide)
    · rw [e4] at hpf; exact absurd hpf (by decide)
    · tauto
    · rw [e9] at hpf; exact absurd hpf (by decide)
    · tauto
    · tauto
    · tauto
  · intro hd
    rcases hd with rfl | rfl | rfl | rfl
    · refine ⟨⟨by decide, e6⟩, ?_⟩
      intro p hp
      rw [show (6 : ℕ).factorization p = _ from (by rw [show (6 : ℕ) = 2 ^ 1 * 3 ^ 1 by norm_num, fact_23]), show (36 : ℕ).factorization p = _ from (by rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num, fact_23])]
      rcases hp with rfl | rfl <;> decide
    · refine ⟨⟨by decide, e12⟩, ?_⟩
      intro p hp
      rw [show (12 : ℕ).factorization p = _ from (by rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num, fact_23]), show (36 : ℕ).factorization p = _ from (by rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num, fact_23])]
      rcases hp with rfl | rfl <;> decide
    · refine ⟨⟨by decide, e18⟩, ?_⟩
      intro p hp
      rw [show (18 : ℕ).factorization p = _ from (by rw [show (18 : ℕ) = 2 ^ 1 * 3 ^ 2 by norm_num, fact_23]), show (36 : ℕ).factorization p = _ from (by rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num, fact_23])]
      rcases hp with rfl | rfl <;> decide
    · refine ⟨⟨by decide, hn⟩, ?_⟩
      intro p hp
      exact dvd_rfl

/--
**The e-perfect number conjecture.** Every e-perfect number is divisible by $36$.
-/
@[category research open, AMS 11]
theorem e_perfect_dvd_thirty_six (n : ℕ) (h : IsEPerfect n) : 36 ∣ n := by
  sorry

/-- $36$ is e-perfect: its e-divisors are $6, 12, 18, 36$. -/
@[category test, AMS 11]
theorem isEPerfect_thirty_six : IsEPerfect 36 := by
  unfold IsEPerfect
  rw [eDivisors_36]
  decide

/-- $0$ is not e-perfect. -/
@[category test, AMS 11]
theorem not_isEPerfect_zero : ¬ IsEPerfect 0 := by
  simp [IsEPerfect]

/-- $1$ is not e-perfect: its only exponential divisor is $1$. -/
@[category test, AMS 11]
theorem not_isEPerfect_one : ¬ IsEPerfect 1 := by
  simp [IsEPerfect, eDivisors]
  norm_num [Finset.sum_filter]

end OeisA54979
