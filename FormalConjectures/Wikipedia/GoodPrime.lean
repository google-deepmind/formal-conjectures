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
# Good primes

Write $p_n$ for the $n$-th prime number, so that $p_1 = 2$, $p_2 = 3$, $p_3 = 5$, and so on. A
prime $p_n$ is a **good prime** if its square is larger than the product of the two primes that
sit the same number of places before and after it in the sequence of primes, for every such
distance:
$$p_n^2 > p_{n-i} \cdot p_{n+i} \qquad \text{for all } 1 \le i \le n - 1.$$
For example, $5 = p_3$ is a good prime because $5^2 = 25 > 3 \cdot 7 = 21$ and
$25 > 2 \cdot 11 = 22$.

The first good primes are $5, 11, 17, 29, 37, 41, 53, \dots$ (\`OEIS A028388\`). Selfridge
conjectured, and Pomerance proved, that there are infinitely many good primes. Pomerance asked
whether the good primes have density zero among the primes, and this is still open.

In this file the $n$-th prime is \`Nat.nth Nat.Prime\`, which is $0$-indexed:
\`Nat.nth Nat.Prime 0 = 2\`. So if $p = p_n$ is the $n$-th prime, its index is
$k = n - 1 = $ \`Nat.count Nat.Prime p\`, and the condition $1 \le i \le n - 1$ becomes
$1 \le i \le k$.

*References:*
- [Wikipedia, Good prime](https://en.wikipedia.org/wiki/Good_prime)
- [OEIS A028388](https://oeis.org/A028388)
- [Wolfram MathWorld, Good Prime](https://mathworld.wolfram.com/GoodPrime.html)
- Pomerance, C. (1979). *The prime number graph*, Math. Comp. 33 (145), 399–408.
- Guy, R. K. (1994). *Unsolved Problems in Number Theory*, 2nd ed., §A14, Springer.
-/

@[expose] public section

namespace GoodPrime

/--
A prime $p = p_n$ is a *good prime* if $p_n^2 > p_{n-i} \cdot p_{n+i}$ for all
$1 \le i \le n - 1$, where $p_n$ denotes the $n$-th prime.

In $0$-indexed notation, with $k = $ \`Nat.count Nat.Prime p\` the index of $p$, this says that
$p^2 > p_{k-i} \cdot p_{k+i}$ for all $1 \le i \le k$. The condition $5 \le p$ excludes $p = 2$
and $p = 3$: the condition is vacuous for $2 = p_1$, and $3 = p_2$ fails it since
$3^2 = 9 < 10 = 2 \cdot 5$.
-/
def IsGoodPrime (p : ℕ) : Prop :=
  p.Prime ∧ 5 ≤ p ∧ ∀ i, 1 ≤ i → i ≤ Nat.count Nat.Prime p →
    p ^ 2 > Nat.nth Nat.Prime (Nat.count Nat.Prime p - i) *
      Nat.nth Nat.Prime (Nat.count Nat.Prime p + i)

/--
**Density of the good primes** (Pomerance). Do the good primes have density zero among the primes?
That is, writing $G(x)$ for the number of good primes up to $x$ and $\pi(x)$ for the number of
primes up to $x$, does $G(x) / \pi(x) \to 0$ as $x \to \infty$?
-/
@[category research open, question, AMS 11]
theorem good_primes_density_zero :
    {p : ℕ | IsGoodPrime p}.HasDensity 0 {p : ℕ | p.Prime} := by
  sorry

/-- The index of $5 = p_3$ in the $0$-indexed enumeration of the primes is $2$. -/
@[category API, AMS 11]
private lemma count_prime_five : Nat.count Nat.Prime 5 = 2 := by decide

/-- The index of $7 = p_4$ in the $0$-indexed enumeration of the primes is $3$. -/
@[category API, AMS 11]
private lemma count_prime_seven : Nat.count Nat.Prime 7 = 3 := by decide

/-- The index of $11 = p_5$ in the $0$-indexed enumeration of the primes is $4$. -/
@[category API, AMS 11]
private lemma count_prime_eleven : Nat.count Nat.Prime 11 = 4 := by decide

/-- $5$ is a good prime: $25 > 3 \cdot 7 = 21$ and $25 > 2 \cdot 11 = 22$. -/
@[category test, AMS 11]
theorem isGoodPrime_five : IsGoodPrime 5 := by
  refine ⟨by decide, by norm_num, fun i hi hik => ?_⟩
  rw [count_prime_five] at hik ⊢
  interval_cases i
  · rw [show 2 - 1 = 1 from rfl, show 2 + 1 = 3 from rfl, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_three_eq_seven]
    norm_num
  · rw [show 2 - 2 = 0 from rfl, show 2 + 2 = 4 from rfl, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_four_eq_eleven]
    norm_num

/-- $11$ is a good prime: $121 > 7 \cdot 13$, $121 > 5 \cdot 17$, $121 > 3 \cdot 19$ and
$121 > 2 \cdot 23$. -/
@[category test, AMS 11]
theorem isGoodPrime_eleven : IsGoodPrime 11 := by
  refine ⟨by decide, by norm_num, fun i hi hik => ?_⟩
  rw [count_prime_eleven] at hik ⊢
  interval_cases i
  · rw [show 4 - 1 = 3 from rfl, show 4 + 1 = 5 from rfl, Nat.nth_prime_three_eq_seven,
      Nat.nth_prime_five_eq_thirteen]
    norm_num
  · rw [show 4 - 2 = 2 from rfl, show 4 + 2 = 6 from rfl, Nat.nth_prime_two_eq_five,
      Nat.nth_prime_six_eq_seventeen]
    norm_num
  · rw [show 4 - 3 = 1 from rfl, show 4 + 3 = 7 from rfl, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_seven_eq_nineteen]
    norm_num
  · rw [show 4 - 4 = 0 from rfl, show 4 + 4 = 8 from rfl, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_eight_eq_twentyThree]
    norm_num

/-- $7$ is not a good prime: $7^2 = 49 < 55 = 5 \cdot 11$. -/
@[category test, AMS 11]
theorem not_isGoodPrime_seven : ¬ IsGoodPrime 7 := by
  rintro ⟨-, -, h⟩
  have h1 := h 1 le_rfl (by rw [count_prime_seven]; norm_num)
  rw [count_prime_seven, show 3 - 1 = 2 from rfl, show 3 + 1 = 4 from rfl,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_four_eq_eleven] at h1
  norm_num at h1

/-- $3$ is not a good prime, since it is less than $5$. -/
@[category test, AMS 11]
theorem not_isGoodPrime_three : ¬ IsGoodPrime 3 := by
  rintro ⟨-, h, -⟩
  norm_num at h

/-- $9$ is not a good prime, since it is not prime. -/
@[category test, AMS 11]
theorem not_isGoodPrime_nine : ¬ IsGoodPrime 9 := by
  rintro ⟨h, -, -⟩
  norm_num at h

end GoodPrime
