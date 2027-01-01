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
# Infinitely many base-$b$ repunit primes

The base-$b$ repunit of length $n$ is $R_n(b) = (b^n - 1)/(b - 1)$, the number whose $n$ digits in
base $b$ are all $1$. For $b = 2$ these are the Mersenne numbers, and for $b = 10$ the decimal
repunits. The decimal case is stated in `Wikipedia/RepunitPrime.lean`.

The Wikipedia article on repunits says that it is conjectured that there are infinitely many
base-$b$ repunit primes whenever $b$ is neither a perfect power nor of the form $-4k^4$. The source
conjecture also allows negative bases. This file formalizes only the case $b \ge 2$, where the
condition $-4k^4$ cannot hold.

If $n$ is composite then $R_n(b)$ is composite, so it is enough to look at prime lengths. If $b$ is
a perfect power then, by the Wikipedia article, at most one length $n$ makes the base-$b$
repunit prime.

*References:*
- [Wikipedia: Repunit](https://en.wikipedia.org/wiki/Repunit), section on generalized repunit primes.
-/

@[expose] public section

namespace GeneralizedRepunitPrime

/-- The base-`b` repunit of length `n`: $R_n(b) = 1 + b + \cdots + b^{n-1}$. -/
def repunit (b n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, b ^ i

/--
For every base $b \ge 2$ that is not a perfect power, there are infinitely many primes $p$ such
that the base-$b$ repunit of length $p$ is prime.
-/
@[category research open, AMS 11]
theorem infinitely_many_generalized_repunit_primes (b : ℕ) (hb : 2 ≤ b)
    (hpow : ¬ Nat.IsPerfectPower b) :
    {p : ℕ | p.Prime ∧ (repunit b p).Prime}.Infinite := by
  sorry

/-- Sanity check: the base-$2$ repunit of length $5$ is $31$, which is prime. -/
@[category test, AMS 11]
theorem repunit_two_five_prime : (repunit 2 5).Prime := by
  norm_num [repunit, Finset.sum_range_succ]

/-- Sanity check: the base-$10$ repunit of length $3$ is $111 = 3 \cdot 37$, which is composite. -/
@[category test, AMS 11]
theorem not_repunit_ten_three_prime : ¬ (repunit 10 3).Prime := by
  norm_num [repunit, Finset.sum_range_succ, Nat.prime_def_lt]
  exact ⟨3, by norm_num, by norm_num, by norm_num⟩

/-- Sanity check: $9$ is a perfect power, so the hypothesis excludes it. -/
@[category test, AMS 11]
theorem isPerfectPower_nine : Nat.IsPerfectPower 9 :=
  ⟨3, 2, by norm_num, by norm_num, by norm_num⟩

end GeneralizedRepunitPrime
