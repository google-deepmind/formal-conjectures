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
# Pi primes

A **pi prime** is a prime number formed by the initial digits of the decimal expansion of $\pi$.
Writing $\pi_n$ for the integer formed by the first $n$ digits of $\pi$, so that
$\pi_1 = 3$, $\pi_2 = 31$, $\pi_3 = 314$, and so on, the number $\pi_n$ is a pi prime when it is
prime. Since $\pi = 3.14159265\ldots$, one has $\pi_n = \lfloor \pi \cdot 10^{n-1} \rfloor$.

The known pi primes are $\pi_1 = 3$, $\pi_2 = 31$, $\pi_6 = 314159$, $\pi_{38}$ and
$\pi_{16208}$ (`OEIS A005042`). The next candidates, with $47577$, $78073$ and $613373$ digits,
are only known to be probable primes. A heuristic argument suggests that there are infinitely many
pi primes, but this is not known.

*References:*
- [Wikipedia, Pi prime](https://en.wikipedia.org/wiki/Pi_prime)
- [OEIS A005042](https://oeis.org/A005042)
- [OEIS A060421](https://oeis.org/A060421)
- [Wolfram MathWorld, Pi-Prime](https://mathworld.wolfram.com/Pi-Prime.html)
-/

@[expose] public section

namespace PiPrime

/--
The integer $\pi_n$ formed by the first $n$ digits of $\pi$, that is
$\pi_n = \lfloor \pi \cdot 10^{n-1} \rfloor$. For $n = 0$ this gives $3$, since natural number subtraction truncates $0 - 1$ to $0$.
-/
noncomputable def piPrefix (n : ℕ) : ℕ := ⌊Real.pi * 10 ^ (n - 1)⌋₊

/--
$n$ is a *pi prime index* if $n \ge 1$ and the integer formed by the first $n$ digits of $\pi$
is prime.
-/
def IsPiPrimeIndex (n : ℕ) : Prop := 1 ≤ n ∧ (piPrefix n).Prime

/--
**Infinitely many pi primes.** Are there infinitely many $n$ such that the integer formed by the
first $n$ digits of $\pi$ is prime? A heuristic argument suggests that the answer is yes.
-/
@[category research open, question, AMS 11]
theorem infinitely_many_pi_primes : {n : ℕ | IsPiPrimeIndex n}.Infinite := by
  sorry

/-- $\pi_1 = 3$. -/
@[category test, AMS 11]
theorem piPrefix_one : piPrefix 1 = 3 := by
  rw [piPrefix, Nat.floor_eq_iff (by positivity)]
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  norm_num at *
  constructor <;> linarith

/-- $\pi_2 = 31$. -/
@[category test, AMS 11]
theorem piPrefix_two : piPrefix 2 = 31 := by
  rw [piPrefix, Nat.floor_eq_iff (by positivity)]
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  norm_num at *
  constructor <;> linarith

/-- $\pi_3 = 314$. -/
@[category test, AMS 11]
theorem piPrefix_three : piPrefix 3 = 314 := by
  rw [piPrefix, Nat.floor_eq_iff (by positivity)]
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  norm_num at *
  constructor <;> linarith

/-- $\pi_6 = 314159$. -/
@[category test, AMS 11]
theorem piPrefix_six : piPrefix 6 = 314159 := by
  rw [piPrefix, Nat.floor_eq_iff (by positivity)]
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  norm_num at *
  constructor <;> linarith

/-- $1$ is a pi prime index, since $\pi_1 = 3$ is prime. -/
@[category test, AMS 11]
theorem isPiPrimeIndex_one : IsPiPrimeIndex 1 := by
  refine ⟨le_rfl, ?_⟩
  rw [piPrefix_one]
  norm_num

/-- $2$ is a pi prime index, since $\pi_2 = 31$ is prime. -/
@[category test, AMS 11]
theorem isPiPrimeIndex_two : IsPiPrimeIndex 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [piPrefix_two]
  norm_num

/-- $6$ is a pi prime index, since $\pi_6 = 314159$ is prime. -/
@[category test, AMS 11]
theorem isPiPrimeIndex_six : IsPiPrimeIndex 6 := by
  refine ⟨by norm_num, ?_⟩
  rw [piPrefix_six]
  norm_num

/-- $3$ is not a pi prime index, since $\pi_3 = 314 = 2 \cdot 157$ is composite. -/
@[category test, AMS 11]
theorem not_isPiPrimeIndex_three : ¬ IsPiPrimeIndex 3 := by
  rintro ⟨-, h⟩
  rw [piPrefix_three] at h
  norm_num at h

end PiPrime
