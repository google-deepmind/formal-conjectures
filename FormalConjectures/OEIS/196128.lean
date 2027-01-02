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
# OEIS A196128

Let $p_k$ denote the $k$-th prime number ($p_0 = 2, p_1 = 3, \dots$).
Let $\text{primorial}(n)$ be the product of all primes $p \le n$ (OEIS A002110).
OEIS A196128 describes the largest prime $p_i$ such that the sum of $n$ consecutive primes
starting from $p_i$ is at most the primorial of $n$.
It is conjectured that there exists some even $n$ such that the sum of $n$ consecutive
primes equals the primorial of $n$.

*References:*
- [OEIS A196128](https://oeis.org/A196128)
-/

@[expose] public section

namespace OeisA196128

/-- The primorial of $n$: the product of all primes $p \le n$ (OEIS A002110). -/
def primorial (n : ℕ) : ℕ := ((Finset.range (n + 1)).filter Nat.Prime).prod id

/--
There exists a positive integer $n$ (conjecturally even) such that the sum of $n$ consecutive
primes starting at index $i$ is equal to the primorial of $n$.
-/
@[category research open, AMS 11]
theorem exists_consecutive_prime_sum_eq_primorial :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ i : ℕ, (Finset.range n).sum (fun t => Nat.nth Nat.Prime (i + t)) = primorial n := by
  sorry

end OeisA196128
