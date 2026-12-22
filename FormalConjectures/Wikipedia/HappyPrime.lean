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
# Happy primes

A *happy number* is a positive integer that eventually reaches $1$ when it is repeatedly replaced
by the sum of the squares of its decimal digits. For example,
$$13 \mapsto 1^2 + 3^2 = 10 \mapsto 1^2 + 0^2 = 1,$$
so $13$ is happy, whereas $4 \mapsto 16 \mapsto 37 \mapsto 58 \mapsto 89 \mapsto 145 \mapsto 42
\mapsto 20 \mapsto 4$ falls into a cycle and is unhappy. A *happy prime* is a prime number that is
also a happy number; the first few are $7, 13, 19, 23, 31, 79, 97$.

It is conjectured that there are infinitely many happy primes. There are infinitely many happy
numbers (for instance all powers of $10$), but it is not known whether infinitely many of them
are prime.

*References:*
- [Wikipedia, Happy number](https://en.wikipedia.org/wiki/Happy_number#Happy_primes)
- [OEIS A035497](https://oeis.org/A035497)
- [OEIS A007770](https://oeis.org/A007770)
-/

@[expose] public section

namespace HappyPrime

/-- The sum of the squares of the decimal digits of `n`. -/
def sumSqDigits (n : ℕ) : ℕ := ((Nat.digits 10 n).map (· ^ 2)).sum

/-- A *happy number* is a positive integer that eventually reaches `1` under iteration of the
sum of the squares of its decimal digits. -/
def IsHappy (n : ℕ) : Prop := ∃ k : ℕ, (sumSqDigits^[k]) n = 1

/-- A *happy prime* is a prime number that is also a happy number. -/
def IsHappyPrime (p : ℕ) : Prop := p.Prime ∧ IsHappy p

/--
**Happy prime conjecture.** Are there infinitely many happy primes?
-/
@[category research open, AMS 11]
theorem infinite_happy_primes : {p : ℕ | IsHappyPrime p}.Infinite := by
  sorry

/-- The sum of the squares of the digits of $0$ is $0$. -/
@[category test, AMS 11]
theorem sumSqDigits_zero : sumSqDigits 0 = 0 := rfl

/-- $0$ is a fixed point of the sum of squared digits, so $0$ is not happy. -/
@[category test, AMS 11]
theorem not_isHappy_zero : ¬ IsHappy 0 := by
  have h : ∀ k : ℕ, (sumSqDigits^[k]) 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  rintro ⟨k, hk⟩
  rw [h k] at hk
  exact absurd hk (by norm_num)

/-- $7$ is happy: $7 mapsto 49 mapsto 97 mapsto 130 mapsto 10 mapsto 1$. -/
@[category test, AMS 11]
theorem isHappy_seven : IsHappy 7 := ⟨5, by decide⟩

/-- $7$ is a happy prime. -/
@[category test, AMS 11]
theorem isHappyPrime_seven : IsHappyPrime 7 := ⟨by norm_num, isHappy_seven⟩

/-- $13$ is happy: $13 mapsto 10 mapsto 1$. -/
@[category test, AMS 11]
theorem isHappyPrime_thirteen : IsHappyPrime 13 := ⟨by norm_num, ⟨2, by decide⟩⟩

/-- $19$ is happy: $19 mapsto 82 mapsto 68 mapsto 100 mapsto 1$. -/
@[category test, AMS 11]
theorem isHappyPrime_nineteen : IsHappyPrime 19 := ⟨by norm_num, ⟨4, by decide⟩⟩

/-- $4$ is unhappy: its trajectory is the cycle $4, 16, 37, 58, 89, 145, 42, 20$. -/
@[category test, AMS 11]
theorem not_isHappy_four : ¬ IsHappy 4 := by
  let C : Finset ℕ := {4, 16, 37, 58, 89, 145, 42, 20}
  have hC : ∀ m ∈ C, sumSqDigits m ∈ C := by decide
  have key : ∀ k : ℕ, (sumSqDigits^[k]) 4 ∈ C := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [Function.iterate_succ_apply']; exact hC _ ih
  rintro ⟨k, hk⟩
  have := key k
  rw [hk] at this
  revert this
  decide

/-- $2$ is not a happy prime, since $2 mapsto 4$ and $4$ is unhappy. -/
@[category test, AMS 11]
theorem not_isHappyPrime_two : ¬ IsHappyPrime 2 := by
  rintro ⟨-, k, hk⟩
  cases k with
  | zero => exact absurd hk (by norm_num)
  | succ k =>
    rw [Function.iterate_succ_apply, show sumSqDigits 2 = 4 by decide] at hk
    exact not_isHappy_four ⟨k, hk⟩

/-- Appending a zero does not change the sum of the squares of the digits. -/
@[category API, AMS 11]
theorem sumSqDigits_ten_mul (n : ℕ) : sumSqDigits (10 * n) = sumSqDigits n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rfl
  · simp [sumSqDigits, Nat.digits_base_mul (b := 10) (by norm_num) hpos]

/-- Happiness is preserved by appending a zero: if $n$ is happy then so is $10n$. -/
@[category API, AMS 11]
theorem IsHappy.ten_mul {n : ℕ} (hn : IsHappy n) : IsHappy (10 * n) := by
  obtain ⟨k, hk⟩ := hn
  rcases k with _ | k
  · -- here $n = 1$, so $10n = 10$ and one step gives $1$.
    simp only [Function.iterate_zero, id_eq] at hk
    subst hk
    exact ⟨1, by decide⟩
  · refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply, sumSqDigits_ten_mul, ← Function.iterate_succ_apply]
    exact hk

/-- There are infinitely many happy numbers: every power of $10$ is happy. -/
@[category API, AMS 11]
theorem infinite_happy : {n : ℕ | IsHappy n}.Infinite := by
  have hpow : ∀ m : ℕ, IsHappy (10 ^ m) := by
    intro m
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m ih => rw [pow_succ']; exact ih.ten_mul
  refine (Set.infinite_range_of_injective (f := fun m : ℕ => 10 ^ m) ?_).mono ?_
  · intro a b h
    exact Nat.pow_right_injective (by norm_num) h
  · rintro _ ⟨m, rfl⟩
    exact hpow m

end HappyPrime
