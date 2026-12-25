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
# Motzkin primes

The *Motzkin numbers* $M_n$ count the ways of drawing any number of non-intersecting chords
between $n$ labelled points on a circle. They are given by
$$M_n = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} C_k,$$
where $C_k$ is the $k$-th Catalan number, and begin
$1, 1, 2, 4, 9, 21, 51, 127, 323, 835, \dots$

A *Motzkin prime* is a Motzkin number that is prime. Four Motzkin primes are known:
$2, 127, 15511, 953467954114363$, and no further index below $2 \cdot 10^7$ gives a prime.
Batalov noted that the sequence of Motzkin primes may well be finite, since for large $n$ the
Motzkin numbers tend to have small prime factors. It is an open question whether there are
infinitely many Motzkin primes.

*References:*
- [Wikipedia, Motzkin number](https://en.wikipedia.org/wiki/Motzkin_number#Properties)
- [OEIS A092832](https://oeis.org/A092832)
- [OEIS A092831](https://oeis.org/A092831)
- [OEIS A001006](https://oeis.org/A001006)
-/

@[expose] public section

namespace MotzkinPrime

open Nat

/-- The $n$-th Motzkin number $M_n = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} C_k$. -/
def motzkin (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * catalan k

/-- A *Motzkin prime* is a prime number that is a Motzkin number. -/
def IsMotzkinPrime (p : ℕ) : Prop := p.Prime ∧ ∃ n : ℕ, motzkin n = p

/--
**Motzkin prime problem.** Are there infinitely many Motzkin primes?
-/
@[category research open, question, AMS 5 11]
theorem infinite_motzkin_primes : {p : ℕ | IsMotzkinPrime p}.Infinite := by
  sorry

/--
The Motzkin prime problem, phrased in terms of indices: are there infinitely many $n$ such that
$M_n$ is prime?
-/
@[category research open, question, AMS 5 11]
theorem infinite_motzkin_primes.variant : {n : ℕ | (motzkin n).Prime}.Infinite := by
  sorry

/-! ### Values of the Motzkin numbers -/

@[category test, AMS 5]
theorem motzkin_zero : motzkin 0 = 1 := by decide +kernel

@[category test, AMS 5]
theorem motzkin_one : motzkin 1 = 1 := by decide +kernel

@[category test, AMS 5]
theorem motzkin_two : motzkin 2 = 2 := by decide +kernel

@[category test, AMS 5]
theorem motzkin_three : motzkin 3 = 4 := by decide +kernel

@[category test, AMS 5]
theorem motzkin_four : motzkin 4 = 9 := by decide +kernel

@[category test, AMS 5]
theorem motzkin_five : motzkin 5 = 21 := by decide +kernel

@[category test, AMS 5]
theorem motzkin_six : motzkin 6 = 51 := by decide +kernel

@[category test, AMS 5]
theorem motzkin_seven : motzkin 7 = 127 := by decide +kernel

@[category test, AMS 5]
theorem motzkin_eight : motzkin 8 = 323 := by decide +kernel

@[category test, AMS 5]
theorem motzkin_nine : motzkin 9 = 835 := by decide +kernel

/-! ### Basic properties -/

/-- The Motzkin numbers are monotone. -/
@[category API, AMS 5]
theorem motzkin_mono : Monotone motzkin := by
  intro m n hmn
  unfold motzkin
  calc ∑ k ∈ Finset.range (m / 2 + 1), m.choose (2 * k) * catalan k
      ≤ ∑ k ∈ Finset.range (m / 2 + 1), n.choose (2 * k) * catalan k :=
        Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (Nat.choose_le_choose _ hmn)
    _ ≤ ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * catalan k :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-- Every Motzkin number is positive, since the $k = 0$ term of the sum is $1$. -/
@[category API, AMS 5]
theorem motzkin_pos (n : ℕ) : 0 < motzkin n := by
  have h : (1 : ℕ) ≤ motzkin n := by
    have := Finset.single_le_sum (f := fun k => n.choose (2 * k) * catalan k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos (n / 2)))
    simpa [motzkin] using this
  exact h

/-- For $n \ge 2$, the Motzkin number $M_n$ is at least $1 + \binom{n}{2}$. -/
@[category API, AMS 5]
theorem one_add_choose_two_le_motzkin {n : ℕ} (hn : 2 ≤ n) : 1 + n.choose 2 ≤ motzkin n := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n / 2 + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_range]
    omega
  have hsum := Finset.sum_le_sum_of_subset (f := fun k => n.choose (2 * k) * catalan k) hsub
  have hpair : ∑ k ∈ ({0, 1} : Finset ℕ), n.choose (2 * k) * catalan k = 1 + n.choose 2 := by
    rw [Finset.sum_pair (by norm_num)]
    simp [catalan_one]
  unfold motzkin
  omega

/-- $n \le M_n$ for every $n$. -/
@[category API, AMS 5]
theorem le_motzkin (n : ℕ) : n ≤ motzkin n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · exact Nat.zero_le _
    · rw [motzkin_one]
  · have h1 := one_add_choose_two_le_motzkin h
    have h2 : n - 1 ≤ n.choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      nlinarith
    omega

/-! ### Small Motzkin primes and non-examples -/

/-- $M_2 = 2$ is a Motzkin prime. -/
@[category test, AMS 5 11]
theorem isMotzkinPrime_two : IsMotzkinPrime 2 := ⟨by norm_num, 2, motzkin_two⟩

/-- $M_7 = 127$ is a Motzkin prime. -/
@[category test, AMS 5 11]
theorem isMotzkinPrime_127 : IsMotzkinPrime 127 := ⟨by norm_num, 7, motzkin_seven⟩

/-- $M_{12} = 15511$ is a Motzkin prime. -/
@[category test, AMS 5 11]
theorem isMotzkinPrime_15511 : IsMotzkinPrime 15511 :=
  ⟨by norm_num, 12, by decide +kernel⟩

/-- $M_3 = 4$ is not prime. -/
@[category test, AMS 5 11]
theorem not_prime_motzkin_three : ¬ (motzkin 3).Prime := by
  rw [motzkin_three]; norm_num

/-- $M_8 = 323 = 17 \cdot 19$ is not prime. -/
@[category test, AMS 5 11]
theorem not_prime_motzkin_eight : ¬ (motzkin 8).Prime := by
  rw [motzkin_eight]; norm_num

/-- $3$ is prime but not a Motzkin number, hence not a Motzkin prime. -/
@[category test, AMS 5 11]
theorem not_isMotzkinPrime_three : ¬ IsMotzkinPrime 3 := by
  rintro ⟨-, n, hn⟩
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> revert hn <;> decide +kernel
  · have h3 : motzkin 3 ≤ motzkin n := motzkin_mono h
    rw [motzkin_three, hn] at h3
    exact absurd h3 (by norm_num)

/-- The two phrasings of the Motzkin prime problem are equivalent. -/
@[category test, AMS 5 11]
theorem indices_infinite_iff_infinite_motzkin_primes :
    type_of% infinite_motzkin_primes.variant ↔ type_of% infinite_motzkin_primes := by
  simp only [Set.infinite_iff_exists_gt]
  constructor
  · intro h a
    obtain ⟨b, hb, hba⟩ := h (a + 1)
    refine ⟨motzkin b, ⟨hb, b, rfl⟩, ?_⟩
    have h1 : b ≤ motzkin b := le_motzkin b
    omega
  · intro h a
    obtain ⟨p, ⟨hp, n, rfl⟩, hpa⟩ := h (motzkin a)
    refine ⟨n, hp, ?_⟩
    by_contra hle
    have := motzkin_mono (not_lt.mp hle)
    omega

end MotzkinPrime
