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
# The factorial separation conjecture

*Reference:* [arxiv/2610.25661](https://arxiv.org/abs/2610.25661)
**The factorial separation conjecture**
by *Valmir Krasniqi*
-/

@[expose] public section

namespace Arxiv.«2610.25661»

/--
**Factorial Separation Conjecture** (Conjecture 1.1): for every $n \ge 8$ and all integers
$m, k \ge 2$, the factorial $n!$ and the perfect power $m^k$ differ by more than $n$:
$$|n! - m^k| > n.$$
-/
@[category research open, AMS 11]
theorem factorial_separation (n m k : ℕ) (hn : 8 ≤ n) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ) ^ k| := by
  sorry

/--
The paper proves the conjecture when the exponent $k$ is divisible by $3$ (Theorem 4.3).
It then holds already for $n \ge 6$.
-/
@[category research solved, AMS 11]
theorem factorial_separation.variants.dvd_three (n m k : ℕ) (hn : 6 ≤ n) (hm : 2 ≤ m)
    (hk : 2 ≤ k) (h3 : 3 ∣ k) :
    (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ) ^ k| := by
  sorry

/-- The paper proves the conjecture for even exponents $k \ge 4$ (Corollary 5.6). -/
@[category research solved, AMS 11]
theorem factorial_separation.variants.even_exponent (n m k : ℕ) (hn : 8 ≤ n) (hm : 2 ≤ m)
    (hk : 4 ≤ k) (heven : Even k) :
    (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ) ^ k| := by
  sorry

/--
The paper proves the conjecture when every prime factor of $m$ is at most $n + 2$
(Theorem 2.8).
-/
@[category research solved, AMS 11]
theorem factorial_separation.variants.small_prime_factors (n m k : ℕ) (hn : 8 ≤ n)
    (hm : 2 ≤ m) (hk : 2 ≤ k) (hp : ∀ p ∈ m.primeFactors, p ≤ n + 2) :
    (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ) ^ k| := by
  sorry

/--
The paper proves the conjecture for exponents divisible by $5$ in the range
$8 \le n \le 1100$ (Theorem 6.1).
-/
@[category research solved, AMS 11]
theorem factorial_separation.variants.fifth_powers_finite_range (n m k : ℕ) (hn : 8 ≤ n)
    (hn' : n ≤ 1100) (hm : 2 ≤ m) (hk : 2 ≤ k) (h5 : 5 ∣ k) :
    (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ) ^ k| := by
  sorry

/--
The paper proves the conjecture for exponents divisible by $5$ and all sufficiently large $n$,
with an effective but uncomputed bound (Theorem 6.10).
-/
@[category research solved, AMS 11]
theorem factorial_separation.variants.fifth_powers_large_n :
    ∃ N : ℕ, 1101 ≤ N ∧ ∀ n m k : ℕ, N ≤ n → 2 ≤ m → 2 ≤ k → 5 ∣ k →
      (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ) ^ k| := by
  sorry

end Arxiv.«2610.25661»
