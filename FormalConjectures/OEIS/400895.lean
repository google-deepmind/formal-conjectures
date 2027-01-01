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
# Odd primes giving a nonprime difference and a prime difference

For each $n \ge 2$, the sequence counts the odd primes $p < 2n$ for which $2n-p$ is
nonprime and $4n-p$ is prime. In particular, $2n-p$ may equal $1$.

*References:*
- [A400895](https://oeis.org/A400895)
-/

@[expose] public section

namespace OeisA400895

/-- The odd primes below $2n$ that satisfy both conditions on the differences. -/
def witnesses (n : ℕ) : Finset ℕ :=
  (Nat.primesBelow (2 * n)).filter fun p =>
    p % 2 = 1 ∧ ¬ (2 * n - p).Prime ∧ (4 * n - p).Prime

/-- The number of such primes, extended by $a(0) = a(1) = 0$. -/
def a (n : ℕ) : ℕ := (witnesses n).card

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 0 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 0 := by decide

@[category test, AMS 11]
theorem a_6 : a 6 = 1 := by decide

@[category test, AMS 11]
theorem a_8 : a 8 = 0 := by decide

@[category test, AMS 11]
theorem a_12 : a 12 = 0 := by decide

@[category test, AMS 11]
theorem a_13 : a 13 = 2 := by decide

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

/-- The difference $4-3=1$ qualifies because $1$ is nonprime. -/
@[category test, AMS 11]
theorem witnesses_two : witnesses 2 = {3} := by decide

/-- The first input above the conjectured threshold gives the pairs $(21,47)$ and $(15,41)$. -/
@[category test, AMS 11]
theorem witnesses_thirteen : witnesses 13 = {5, 11} := by decide

/-- Membership includes the strict bound that makes both subtractions exact. -/
@[category API, AMS 11]
theorem mem_witnesses {n p : ℕ} :
    p ∈ witnesses n ↔ p < 2 * n ∧ p.Prime ∧ p % 2 = 1 ∧
      ¬ (2 * n - p).Prime ∧ (4 * n - p).Prime := by
  simp only [witnesses, Finset.mem_filter, Nat.mem_primesBelow, and_assoc]

/--
"Conjecture: a(n) > 0 for all n > 12 (i.e., for every even integer m > 24, there exists at least
one odd prime p < m such that m - p is not prime and 2m - p is prime)."
-/
@[category research open, AMS 11]
theorem gupta_conjecture (n : ℕ) (hn : 12 < n) : 0 < a n := by
  sorry

end OeisA400895
