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
# The Waring–Goldbach problem

For $k \ge 1$ and a prime $p$, let $\theta = \theta(k, p)$ be the exponent of $p$ in $k$. Put
$\gamma(k, p) = \theta + 2$ if $p = 2$ and $2 \mid k$, and $\gamma(k, p) = \theta + 1$ otherwise.
Let $K(k) = \prod_{(p - 1) \mid k} p^{\gamma(k, p)}$. Then $H(k)$ is the least $s$ such that
every sufficiently large $n \equiv s \pmod{K(k)}$ is a sum $p_1^k + \dots + p_s^k$ of $k$-th
powers of primes. It is conjectured that $H(k) = k + 1$ for all $k \ge 1$. This is not known
for any $k$. For squares, $K(2) = 24$ and the best known bound is $H(2) \le 5$.

*References:*
* A. V. Kumchev and D. I. Tolev, *An invitation to additive prime number theory*,
  Serdica Math. J. 31 (2005), 1–74, [§1.3 and §5.1](https://arxiv.org/abs/math/0412220).
* L. K. Hua, *Some results in the additive prime number theory*,
  Quart. J. Math. Oxford 9 (1938), 68–80.
-/

@[expose] public section

namespace Arxiv.«math.0412220»

open Filter

/-- `n` is a sum of `s` `k`-th powers of primes. -/
def IsSumOfPrimePowers (k s n : ℕ) : Prop :=
  ∃ p : Fin s → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ k = n

/-- The exponent $\gamma(k, p)$ of $p$ in $K(k)$. -/
def gamma (k p : ℕ) : ℕ :=
  padicValNat p k + if p = 2 ∧ 2 ∣ k then 2 else 1

/-- The modulus $K(k) = \prod_{(p - 1) \mid k} p^{\gamma(k, p)}$. For $k \ge 1$ every such prime
satisfies $p \le k + 1$. -/
def K (k : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (k + 2)).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ k), p ^ gamma k p

@[category test, AMS 11]
theorem K_one : K 1 = 2 := by
  decide +kernel

@[category test, AMS 11]
theorem K_two : K 2 = 24 := by
  decide +kernel

@[category test, AMS 11]
theorem K_four : K 4 = 240 := by
  decide +kernel

@[category test, AMS 11]
theorem isSumOfPrimePowers_two_three_27 : IsSumOfPrimePowers 2 3 27 :=
  ⟨![3, 3, 3], fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]⟩

/-- The Waring–Goldbach conjecture $H(k) \le k + 1$: for $k \ge 1$, every sufficiently large
$n \equiv k + 1 \pmod{K(k)}$ is a sum of $k + 1$ $k$-th powers of primes. The bound
$H(k) \ge k + 1$ follows by counting the integers that are sums of at most $k$ such powers. -/
@[category research open, AMS 11]
theorem waring_goldbach (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n in atTop, n ≡ k + 1 [MOD K k] → IsSumOfPrimePowers k (k + 1) n := by
  sorry

/-- The case $k = 2$ of the conjecture, $H(2) = 3$: every sufficiently large
$n \equiv 3 \pmod{24}$ is a sum of three squares of primes. -/
@[category research open, AMS 11]
theorem waring_goldbach.variants.three_squares :
    ∀ᶠ n in atTop, n ≡ 3 [MOD 24] → IsSumOfPrimePowers 2 3 n := by
  sorry

/-- Every sufficiently large $n \equiv 4 \pmod{24}$ is a sum of four squares of primes. This
follows from `waring_goldbach.variants.three_squares`, since $n - 5^2 \equiv 3 \pmod{24}$.
Kumchev and Tolev report that Harman and Kumchev bounded the number of exceptions up to $x$
by $O(x^{5/14 + \varepsilon})$. -/
@[category research open, AMS 11]
theorem waring_goldbach.variants.four_squares :
    ∀ᶠ n in atTop, n ≡ 4 [MOD 24] → IsSumOfPrimePowers 2 4 n := by
  sorry

/-- Hua's theorem: every sufficiently large $n \equiv 5 \pmod{24}$ is a sum of five squares of
primes, so $H(2) \le 5$. -/
@[category research solved, AMS 11]
theorem waring_goldbach.variants.five_squares :
    ∀ᶠ n in atTop, n ≡ 5 [MOD 24] → IsSumOfPrimePowers 2 5 n := by
  sorry

end Arxiv.«math.0412220»
