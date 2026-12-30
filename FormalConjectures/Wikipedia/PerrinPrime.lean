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
# Perrin primes

The *Perrin sequence* is defined by $P(0) = 3$, $P(1) = 0$, $P(2) = 2$ and
$P(n) = P(n-2) + P(n-3)$ for $n \ge 3$. It begins
$3, 0, 2, 3, 2, 5, 5, 7, 10, 12, 17, 22, 29, 39, 51, 68, 90, 119, 158, 209, 277, \dots$

A *Perrin prime* is a Perrin number that is prime. The first few are
$2, 3, 5, 7, 17, 29, 277, 367, 853, 14197, 43721$, arising at indices
$0, 2, 3, 4, 5, 6, 7, 10, 12, 20, 21, 24, 34, 38, \dots$. As for the Fibonacci primes, it is not
known whether there are infinitely many Perrin primes.

(Perrin primes should not be confused with *Perrin pseudoprimes*, composite numbers $n$ that
divide $P(n)$; the latter are a separate topic.)

*References:*
- [Wikipedia, Perrin number](https://en.wikipedia.org/wiki/Perrin_number)
- [Wolfram MathWorld, Perrin Prime](https://mathworld.wolfram.com/PerrinPrime.html)
- [Wolfram MathWorld, Integer Sequence Primes](https://mathworld.wolfram.com/IntegerSequencePrimes.html)
- [OEIS A001608](https://oeis.org/A001608)
- [OEIS A074788](https://oeis.org/A074788)
- [OEIS A112881](https://oeis.org/A112881)
-/

@[expose] public section

namespace PerrinPrime

/-- The Perrin sequence: $P(0) = 3$, $P(1) = 0$, $P(2) = 2$ and $P(n+3) = P(n+1) + P(n)$. -/
def perrin : ℕ → ℕ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | n + 3 => perrin (n + 1) + perrin n

/-- A *Perrin prime* is a prime number that is a Perrin number. -/
def IsPerrinPrime (p : ℕ) : Prop := p.Prime ∧ ∃ n : ℕ, perrin n = p

/--
**Perrin prime problem.** Are there infinitely many Perrin primes?
-/
@[category research open, question, AMS 11]
theorem infinite_perrin_primes : {p : ℕ | IsPerrinPrime p}.Infinite := by
  sorry

/--
The Perrin prime problem, phrased in terms of indices: are there infinitely many $n$ such that
$P(n)$ is prime?
-/
@[category research open, question, AMS 11]
theorem infinite_perrin_primes.variant : {n : ℕ | (perrin n).Prime}.Infinite := by
  sorry

/-! ### Values of the Perrin sequence -/

@[category test, AMS 11]
theorem perrin_zero : perrin 0 = 3 := rfl

@[category test, AMS 11]
theorem perrin_one : perrin 1 = 0 := rfl

@[category test, AMS 11]
theorem perrin_two : perrin 2 = 2 := rfl

@[category test, AMS 11]
theorem perrin_three : perrin 3 = 3 := rfl

@[category test, AMS 11]
theorem perrin_five : perrin 5 = 5 := rfl

@[category test, AMS 11]
theorem perrin_seven : perrin 7 = 7 := rfl

@[category test, AMS 11]
theorem perrin_ten : perrin 10 = 17 := rfl

@[category test, AMS 11]
theorem perrin_twelve : perrin 12 = 29 := rfl

@[category test, AMS 11]
theorem perrin_twenty : perrin 20 = 277 := rfl

/-! ### Basic properties -/

/-- The Perrin sequence is monotone from index $4$ onwards. -/
@[category API, AMS 11]
theorem perrin_le_perrin_succ {n : ℕ} (hn : 4 ≤ n) : perrin n ≤ perrin (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, hn with
    | 4, _ => decide
    | 5, _ => decide
    | 6, _ => decide
    | m + 7, _ =>
      have h1 : perrin (m + 5) ≤ perrin (m + 5 + 1) := ih (m + 5) (by omega) (by omega)
      have h2 : perrin (m + 4) ≤ perrin (m + 4 + 1) := ih (m + 4) (by omega) (by omega)
      have e1 : perrin (m + 7) = perrin (m + 5) + perrin (m + 4) := rfl
      have e2 : perrin (m + 8) = perrin (m + 6) + perrin (m + 5) := rfl
      have h1' : perrin (m + 5) ≤ perrin (m + 6) := h1
      have h2' : perrin (m + 4) ≤ perrin (m + 5) := h2
      show perrin (m + 7) ≤ perrin (m + 8)
      omega

/-- The Perrin sequence is monotone on $\{n \mid 4 \le n\}$. -/
@[category API, AMS 11]
theorem perrin_mono {m n : ℕ} (hm : 4 ≤ m) (hmn : m ≤ n) : perrin m ≤ perrin n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (perrin_le_perrin_succ (by omega))

/-- The Perrin sequence grows at least linearly: $n \le 2 P(n)$ for $n \ne 1$. -/
@[category API, AMS 11]
theorem le_two_mul_perrin {n : ℕ} (hn : n ≠ 1) : n ≤ 2 * perrin n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, hn with
    | 0, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | 4, _ => decide
    | 5, _ => decide
    | 6, _ => decide
    | m + 7, _ =>
      have h1 := ih (m + 5) (by omega) (by omega)
      have h2 := ih (m + 4) (by omega) (by omega)
      have e : perrin (m + 7) = perrin (m + 5) + perrin (m + 4) := rfl
      omega

/-! ### Small Perrin primes and non-examples -/

/-- $P(2) = 2$ is a Perrin prime. -/
@[category test, AMS 11]
theorem isPerrinPrime_two : IsPerrinPrime 2 := ⟨by norm_num, 2, perrin_two⟩

/-- $P(3) = 3$ is a Perrin prime. -/
@[category test, AMS 11]
theorem isPerrinPrime_three : IsPerrinPrime 3 := ⟨by norm_num, 3, perrin_three⟩

/-- $P(5) = 5$ is a Perrin prime. -/
@[category test, AMS 11]
theorem isPerrinPrime_five : IsPerrinPrime 5 := ⟨by norm_num, 5, perrin_five⟩

/-- $P(7) = 7$ is a Perrin prime. -/
@[category test, AMS 11]
theorem isPerrinPrime_seven : IsPerrinPrime 7 := ⟨by norm_num, 7, perrin_seven⟩

/-- $P(10) = 17$ is a Perrin prime. -/
@[category test, AMS 11]
theorem isPerrinPrime_seventeen : IsPerrinPrime 17 := ⟨by norm_num, 10, perrin_ten⟩

/-- $P(12) = 29$ is a Perrin prime. -/
@[category test, AMS 11]
theorem isPerrinPrime_twentynine : IsPerrinPrime 29 := ⟨by norm_num, 12, perrin_twelve⟩

/-- $P(20) = 277$ is a Perrin prime. -/
@[category test, AMS 11]
theorem isPerrinPrime_277 : IsPerrinPrime 277 := ⟨by norm_num, 20, perrin_twenty⟩

/-- $P(8) = 10$ is not prime. -/
@[category test, AMS 11]
theorem not_prime_perrin_eight : ¬ (perrin 8).Prime := by
  rw [show perrin 8 = 10 from rfl]; norm_num

/-- $P(9) = 12$ is not prime. -/
@[category test, AMS 11]
theorem not_prime_perrin_nine : ¬ (perrin 9).Prime := by
  rw [show perrin 9 = 12 from rfl]; norm_num

/-- $13$ is prime but not a Perrin number: the sequence jumps from $12$ to $17$. -/
@[category test, AMS 11]
theorem not_isPerrinPrime_thirteen : ¬ IsPerrinPrime 13 := by
  rintro ⟨-, n, hn⟩
  rcases Nat.lt_or_ge n 11 with h | h
  · interval_cases n <;> revert hn <;> decide
  · have h1 : perrin 11 ≤ perrin n := perrin_mono (by omega) h
    rw [show perrin 11 = 22 from rfl] at h1
    omega

/-- The two phrasings of the Perrin prime problem are equivalent. -/
@[category test, AMS 11]
theorem indices_infinite_iff_infinite_perrin_primes :
    type_of% infinite_perrin_primes.variant ↔ type_of% infinite_perrin_primes := by
  simp only [Set.infinite_iff_exists_gt]
  constructor
  · intro h a
    obtain ⟨b, hb, hba⟩ := h (2 * a + 2)
    refine ⟨perrin b, ⟨hb, b, rfl⟩, ?_⟩
    have hb1 : b ≠ 1 := by omega
    have h1 := le_two_mul_perrin hb1
    omega
  · intro h a
    obtain ⟨p, ⟨hp, n, rfl⟩, hpa⟩ := h (perrin (a + 6))
    refine ⟨n, hp, ?_⟩
    by_contra hle
    have hle' : n ≤ a := not_lt.mp hle
    have hsmall : ∀ k, k < 6 → perrin k ≤ 5 := by decide
    have h6 : 5 ≤ perrin 6 := by decide
    rcases Nat.lt_or_ge n 6 with h6n | h6n
    · have := hsmall n h6n
      have := perrin_mono (m := 6) (n := a + 6) (by omega) (by omega)
      omega
    · have := perrin_mono (m := n) (n := a) (by omega) hle'
      have := perrin_mono (m := a) (n := a + 6) (by omega) (by omega)
      omega

end PerrinPrime
