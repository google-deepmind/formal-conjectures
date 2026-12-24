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
# Coleman's Divisibility Conjecture for Highly Abundant Numbers

A **highly abundant number** is a positive integer $n$ such that $\sigma(n) > \sigma(m)$ for
every positive $m < n$, where $\sigma$ is the sum-of-divisors function. The first highly abundant
numbers are $1, 2, 3, 4, 6, 8, 10, 12, 16, 18, 20, 24, 30, 36, \dots$.

Jaycob Coleman (October 16, 2013) conjectured in OEIS A002093 that for every integer $k$ there
exists $A$ such that $k$ divides the $n$-th highly abundant number for all $n > A$; equivalently,
every fixed positive integer divides all sufficiently large highly abundant numbers. Daniel Fischer
proved that every highly abundant number greater than $3$, $20$, $630$ is divisible by $2$, $6$,
$12$ respectively. The analogous statement for superabundant and colossally abundant numbers is
known.

*References:*
- [OEIS A002093](https://oeis.org/A002093)
- [Wikipedia: Highly abundant number](https://en.wikipedia.org/wiki/Highly_abundant_number)
-/

@[expose] public section

namespace HighlyAbundantDivisibility

open scoped ArithmeticFunction.sigma

/--
A *highly abundant number* is a positive integer $n$ with $\sigma(m) < \sigma(n)$ for all
positive $m < n$.
-/
def IsHighlyAbundant (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m < n → σ 1 m < σ 1 n

instance (n : ℕ) : Decidable (IsHighlyAbundant n) :=
  @decidable_of_iff _ _
    (show (0 < n ∧ ∀ m ∈ Finset.Ico 1 n, σ 1 m < σ 1 n) ↔ IsHighlyAbundant n by
      unfold IsHighlyAbundant
      simp only [Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun m hm hmn => h2 m ⟨hm, hmn⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun m ⟨hm, hmn⟩ => h2 m hm hmn⟩)
    inferInstance

/--
**Coleman's divisibility conjecture** ([OEIS A002093](https://oeis.org/A002093), Jaycob Coleman,
Oct 16 2013): for every positive integer $k$, all sufficiently large highly abundant numbers are
divisible by $k$.
-/
@[category research open, AMS 11]
theorem coleman_highly_abundant_divisibility (k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → IsHighlyAbundant n → k ∣ n := by
  sorry

/-- The highly abundant numbers up to $36$ are $1, 2, 3, 4, 6, 8, 10, 12, 16, 18, 20, 24, 30, 36$. -/
@[category test, AMS 11]
theorem isHighlyAbundant_le_36 (n : ℕ) (hn : n ≤ 36) :
    IsHighlyAbundant n ↔
      n ∈ ({1, 2, 3, 4, 6, 8, 10, 12, 16, 18, 20, 24, 30, 36} : Finset ℕ) := by
  revert n
  decide +kernel

/-- $5$ is not highly abundant, since $\sigma(4) = 7 > 6 = \sigma(5)$. -/
@[category test, AMS 11]
theorem not_isHighlyAbundant_five : ¬ IsHighlyAbundant 5 := by
  decide +kernel

end HighlyAbundantDivisibility
