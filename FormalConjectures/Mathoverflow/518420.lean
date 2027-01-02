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
# Mathoverflow 518420

Let $p_n$ denote the $n$-th prime, with $p_1 = 2$, and let $P^+(m)$ denote the largest prime
factor of $m > 1$. It is conjectured that $P^+(2^n p_n + 1) > p_n$ for every integer $n \geq 1$.

*References:*
- [mathoverflow/518420](https://mathoverflow.net/questions/518420), asked by user
  [*MaximkaRpeka123*](https://mathoverflow.net/users/561042/maximkarpeka123).
-/

@[expose] public section

namespace Mathoverflow518420

/-- For every $n \geq 1$, the largest prime factor of $2^n p_n + 1$ is greater than $p_n$. -/
@[category research open, AMS 11]
theorem mathoverflow_518420 :
    ∀ n : ℕ, 1 ≤ n →
      Nat.nth Nat.Prime (n - 1) <
        Nat.maxPrimeFac (2 ^ n * Nat.nth Nat.Prime (n - 1) + 1) := by
  sorry

@[category test, AMS 11]
theorem example_one :
    Nat.nth Nat.Prime (1 - 1) <
      Nat.maxPrimeFac (2 ^ 1 * Nat.nth Nat.Prime (1 - 1) + 1) := by
  simp only [Nat.sub_self, Nat.nth_prime_zero_eq_two]
  have h : (2 ^ 1 * 2 + 1 : ℕ) = 5 := by norm_num
  rw [h, Nat.maxPrimeFac, Nat.primeFactorsList_prime (by norm_num : Nat.Prime 5)]
  norm_num

end Mathoverflow518420
