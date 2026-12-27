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
# Infinitely Many Consecutive Prime Powers

A *prime power* is a number $p^k$ with $p$ prime and $k \ge 1$. It is not known whether there are
infinitely many $n$ such that both $n$ and $n + 1$ are prime powers ([OEIS A006549](https://oeis.org/A006549)).
By Mihăilescu's theorem (formerly Catalan's conjecture), $8$ and $9$ are the only consecutive
perfect powers with exponents greater than $1$, so apart from this pair one of $n$, $n + 1$ is a
power of $2$ and the other is prime. Thus the question is closely tied to the existence of
infinitely many Mersenne primes and Fermat primes.

*References:*
- [Mathematics Stack Exchange: Do there exist arbitrarily large $n$, $n+1$ so that they are both prime powers?](https://math.stackexchange.com/questions/1898960/do-there-exist-arbitrary-large-n-n1-so-that-they-are-both-prime-powers)
- [OEIS A006549](https://oeis.org/A006549)
- [Wikipedia: Catalan's conjecture](https://en.wikipedia.org/wiki/Catalan%27s_conjecture)
-/

@[expose] public section

namespace ConsecutivePrimePowers

/-- A prime power witness: $p^k$ is a prime power when $p$ is prime and $k \ne 0$. -/
@[category test, AMS 11]
theorem isPrimePow_of_pow (p k n : ℕ) (hp : p.Prime) (hk : k ≠ 0) (h : p ^ k = n) :
    IsPrimePow n :=
  ⟨p, k, hp.prime, Nat.pos_of_ne_zero hk, h⟩

/-- $6$ is not a prime power. -/
@[category test, AMS 11]
theorem not_isPrimePow_six : ¬ IsPrimePow 6 := by
  intro h
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff 6).mp h
  have hp' : p.Prime := hp
  have hdvd : p ∣ 6 := hpk ▸ dvd_pow_self p hk.ne'
  have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
  have hp2 := hp'.two_le
  interval_cases p
  · have hk3 : k < 3 := by
      by_contra hc
      have h8 : (2 : ℕ) ^ 3 ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
      rw [hpk] at h8
      norm_num at h8
    rcases k with _ | _ | _ | k; all_goals omega
  · have hk2 : k < 2 := by
      by_contra hc
      have h9 : (3 : ℕ) ^ 2 ∣ 3 ^ k := pow_dvd_pow 3 (by omega)
      rw [hpk] at h9
      norm_num at h9
    rcases k with _ | _ | k; all_goals simp_all
  · exact absurd hp' (by decide)
  · norm_num at hdvd
  · exact absurd hp' (by decide)

/--
**Consecutive prime powers.** Are there infinitely many $n$ such that $n$ and $n + 1$ are both
prime powers? See this [Mathematics Stack Exchange question](https://math.stackexchange.com/questions/1898960/do-there-exist-arbitrary-large-n-n1-so-that-they-are-both-prime-powers).
-/
@[category research open, question, AMS 11]
theorem infinite_consecutive_prime_powers :
    {n : ℕ | IsPrimePow n ∧ IsPrimePow (n + 1)}.Infinite := by
  sorry

/-- $2$ and $3$ are consecutive prime powers. -/
@[category test, AMS 11]
theorem consecutive_prime_powers_two : IsPrimePow 2 ∧ IsPrimePow 3 :=
  ⟨isPrimePow_of_pow 2 1 2 Nat.prime_two (by norm_num) (by norm_num),
    isPrimePow_of_pow 3 1 3 Nat.prime_three (by norm_num) (by norm_num)⟩

/-- $8 = 2^3$ and $9 = 3^2$ are consecutive prime powers. -/
@[category test, AMS 11]
theorem consecutive_prime_powers_eight : IsPrimePow 8 ∧ IsPrimePow 9 :=
  ⟨isPrimePow_of_pow 2 3 8 Nat.prime_two (by norm_num) (by norm_num),
    isPrimePow_of_pow 3 2 9 Nat.prime_three (by norm_num) (by norm_num)⟩

/-- $7$ and $8 = 2^3$ are consecutive prime powers. -/
@[category test, AMS 11]
theorem consecutive_prime_powers_seven : IsPrimePow 7 ∧ IsPrimePow 8 :=
  ⟨isPrimePow_of_pow 7 1 7 (by norm_num) (by norm_num) (by norm_num),
    isPrimePow_of_pow 2 3 8 Nat.prime_two (by norm_num) (by norm_num)⟩

/-- $5$ and $6$ are not consecutive prime powers, since $6$ is not a prime power. -/
@[category test, AMS 11]
theorem not_consecutive_prime_powers_five : ¬ (IsPrimePow 5 ∧ IsPrimePow 6) :=
  fun h => not_isPrimePow_six h.2

end ConsecutivePrimePowers
