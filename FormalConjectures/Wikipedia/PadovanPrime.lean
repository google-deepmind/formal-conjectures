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
# Padovan primes

The *Padovan sequence* is defined by $P(0) = P(1) = P(2) = 1$ and
$P(n) = P(n-2) + P(n-3)$ for $n \ge 3$. It begins
$1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12, 16, 21, 28, 37, 49, 65, 86, 114, 151, \dots$

A *Padovan prime* is a Padovan number that is prime. The first few are
$2, 3, 5, 7, 37, 151, 3329, 23833$, arising at indices
$3, 4, 5, 7, 8, 14, 19, 30, 37, \dots$. As for the Fibonacci primes, it is not known whether
there are infinitely many Padovan primes.

*References:*
- [Wikipedia, Padovan sequence](https://en.wikipedia.org/wiki/Padovan_sequence)
- [Wolfram MathWorld, Padovan Prime](https://mathworld.wolfram.com/PadovanPrime.html)
- [OEIS A000931](https://oeis.org/A000931)
- [OEIS A100891](https://oeis.org/A100891)
- [OEIS A112882](https://oeis.org/A112882)
-/

@[expose] public section

namespace PadovanPrime

/-- The Padovan sequence: $P(0) = P(1) = P(2) = 1$ and $P(n+3) = P(n+1) + P(n)$. -/
def padovan : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => padovan (n + 1) + padovan n

/-- A *Padovan prime* is a prime number that is a Padovan number. -/
def IsPadovanPrime (p : ℕ) : Prop := p.Prime ∧ ∃ n : ℕ, padovan n = p

/--
**Padovan prime problem.** Are there infinitely many Padovan primes?
-/
@[category research open, question, AMS 11]
theorem infinite_padovan_primes : {p : ℕ | IsPadovanPrime p}.Infinite := by
  sorry

/--
The Padovan prime problem, phrased in terms of indices: are there infinitely many $n$ such that
$P(n)$ is prime?
-/
@[category research open, question, AMS 11]
theorem infinite_padovan_primes.variant : {n : ℕ | (padovan n).Prime}.Infinite := by
  sorry

/-! ### Values of the Padovan sequence -/

@[category test, AMS 11]
theorem padovan_three : padovan 3 = 2 := rfl

@[category test, AMS 11]
theorem padovan_four : padovan 4 = 2 := rfl

@[category test, AMS 11]
theorem padovan_five : padovan 5 = 3 := rfl

@[category test, AMS 11]
theorem padovan_seven : padovan 7 = 5 := rfl

@[category test, AMS 11]
theorem padovan_eight : padovan 8 = 7 := rfl

@[category test, AMS 11]
theorem padovan_fourteen : padovan 14 = 37 := rfl

@[category test, AMS 11]
theorem padovan_nineteen : padovan 19 = 151 := rfl

/-! ### Basic properties -/

/-- The Padovan sequence is positive. -/
@[category API, AMS 11]
theorem padovan_pos (n : ℕ) : 0 < padovan n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      rw [padovan]
      have := ih (m + 1) (by omega)
      omega

/-- The Padovan sequence is monotone. -/
@[category API, AMS 11]
theorem padovan_mono : Monotone padovan := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      show padovan (m + 3) ≤ padovan (m + 4)
      have h1 : padovan (m + 2) ≤ padovan (m + 2 + 1) := ih (m + 2) (by omega)
      have h1' : padovan (m + 2) ≤ padovan (m + 3) := h1
      have h2 : padovan m ≤ padovan (m + 1) := ih m (by omega)
      have h3 : padovan (m + 1) ≤ padovan (m + 1 + 1) := ih (m + 1) (by omega)
      have h3' : padovan (m + 1) ≤ padovan (m + 2) := h3
      have e1 : padovan (m + 3) = padovan (m + 1) + padovan m := rfl
      have e2 : padovan (m + 4) = padovan (m + 2) + padovan (m + 1) := rfl
      omega

/-- $P(n) \ge 2$ for $n \ge 3$. -/
@[category API, AMS 11]
theorem two_le_padovan {n : ℕ} (hn : 3 ≤ n) : 2 ≤ padovan n := by
  have := padovan_mono hn
  rwa [padovan_three] at this

/-- The Padovan sequence grows at least linearly: $n \le 3 P(n)$. -/
@[category API, AMS 11]
theorem le_three_mul_padovan (n : ℕ) : n ≤ 3 * padovan n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | m + 6 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have e : padovan (m + 6) = padovan (m + 4) + padovan (m + 3) := rfl
      omega

/-! ### Small Padovan primes and non-examples -/

/-- $P(3) = 2$ is a Padovan prime. -/
@[category test, AMS 11]
theorem isPadovanPrime_two : IsPadovanPrime 2 := ⟨by norm_num, 3, padovan_three⟩

/-- $P(5) = 3$ is a Padovan prime. -/
@[category test, AMS 11]
theorem isPadovanPrime_three : IsPadovanPrime 3 := ⟨by norm_num, 5, padovan_five⟩

/-- $P(8) = 7$ is a Padovan prime. -/
@[category test, AMS 11]
theorem isPadovanPrime_seven : IsPadovanPrime 7 := ⟨by norm_num, 8, padovan_eight⟩

/-- $P(14) = 37$ is a Padovan prime. -/
@[category test, AMS 11]
theorem isPadovanPrime_thirtyseven : IsPadovanPrime 37 := ⟨by norm_num, 14, padovan_fourteen⟩

/-- $P(19) = 151$ is a Padovan prime. -/
@[category test, AMS 11]
theorem isPadovanPrime_151 : IsPadovanPrime 151 := ⟨by norm_num, 19, padovan_nineteen⟩

/-- $P(9) = 9$ is not prime. -/
@[category test, AMS 11]
theorem not_prime_padovan_nine : ¬ (padovan 9).Prime := by
  rw [show padovan 9 = 9 from rfl]; norm_num

/-- $P(6) = 4$ is not prime. -/
@[category test, AMS 11]
theorem not_prime_padovan_six : ¬ (padovan 6).Prime := by
  rw [show padovan 6 = 4 from rfl]; norm_num

/-- $11$ is prime but not a Padovan number: the sequence jumps from $9$ to $12$. -/
@[category test, AMS 11]
theorem not_isPadovanPrime_eleven : ¬ IsPadovanPrime 11 := by
  rintro ⟨-, n, hn⟩
  rcases Nat.lt_or_ge n 10 with h | h
  · interval_cases n <;> revert hn <;> decide
  · have h1 : padovan 10 ≤ padovan n := padovan_mono h
    rw [show padovan 10 = 12 from rfl] at h1
    omega

/-- The two phrasings of the Padovan prime problem are equivalent. -/
@[category test, AMS 11]
theorem indices_infinite_iff_infinite_padovan_primes :
    type_of% infinite_padovan_primes.variant ↔ type_of% infinite_padovan_primes := by
  simp only [Set.infinite_iff_exists_gt]
  constructor
  · intro h a
    obtain ⟨b, hb, hba⟩ := h (3 * a + 3)
    refine ⟨padovan b, ⟨hb, b, rfl⟩, ?_⟩
    have h1 := le_three_mul_padovan b
    omega
  · intro h a
    obtain ⟨p, ⟨hp, n, rfl⟩, hpa⟩ := h (padovan a)
    refine ⟨n, hp, ?_⟩
    by_contra hle
    have := padovan_mono (not_lt.mp hle)
    omega

end PadovanPrime
