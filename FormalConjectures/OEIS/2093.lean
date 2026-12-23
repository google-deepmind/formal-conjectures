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
# OEIS A002093: Highly abundant numbers

A **highly abundant number** is a positive integer $n$ such that $\sigma(n) > \sigma(m)$ for
every $m < n$, where $\sigma$ is the sum-of-divisors function: the values of $\sigma$ at highly
abundant numbers are exactly the record values of $\sigma$. The first highly abundant numbers are
$1, 2, 3, 4, 6, 8, 10, 12, 16, 18, 20, 24, 30, 36, \dots$ (`OEIS A002093`).

A **practical number** is a positive integer $n$ such that every positive integer $m \le n$ is a
sum of distinct divisors of $n$ (`OEIS A005153`).

Jaycob Coleman (October 16, 2013) conjectured in `OEIS A002093` that every highly abundant number
greater than $10$ is practical. This has been verified for the first $10000$ highly abundant
numbers; the bound $10$ is sharp, since $10$ is highly abundant but not practical.

*References:*
- [OEIS A002093](https://oeis.org/A002093)
- [OEIS A005153](https://oeis.org/A005153)
- [Wikipedia, Highly abundant number](https://en.wikipedia.org/wiki/Highly_abundant_number)
- [Wikipedia, Practical number](https://en.wikipedia.org/wiki/Practical_number)
-/

@[expose] public section

namespace OeisA2093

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
The set of all sums of subsets of the divisors of $n$, as a `Finset`.
-/
def divisorSubsetSums (n : ℕ) : Finset ℕ :=
  n.divisors.powerset.image fun s => ∑ d ∈ s, d

/-- A number is practical iff every `m ≤ n` is a sum of a subset of the divisors of `n`. -/
@[category test, AMS 11]
theorem isPractical_iff_forall_mem (n : ℕ) :
    n.IsPractical ↔ ∀ m : ℕ, m ≤ n → m ∈ divisorSubsetSums n := by
  simp only [Nat.IsPractical, subsetSums, Set.mem_ofPred_eq, divisorSubsetSums,
    Finset.mem_image, Finset.mem_powerset]
  refine forall_congr' fun m => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨B, Finset.coe_subset.1 hB, rfl⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨B, Finset.coe_subset.2 hB, rfl⟩

instance (n : ℕ) : Decidable (n.IsPractical) :=
  @decidable_of_iff _ _
    (show (∀ m ∈ Finset.range (n + 1), m ∈ divisorSubsetSums n) ↔ n.IsPractical by
      rw [isPractical_iff_forall_mem]
      simp [Finset.mem_range])
    inferInstance

/--
**Coleman's conjecture** ([OEIS A002093](https://oeis.org/A002093), Jaycob Coleman, Oct 16 2013):
"Conjecture: Every highly abundant number > 10 is practical."
-/
@[category research open, AMS 11]
theorem highly_abundant_practical (n : ℕ) (hn : 10 < n) (h : IsHighlyAbundant n) :
    n.IsPractical := by
  sorry

/-- The highly abundant numbers up to $36$ are $1, 2, 3, 4, 6, 8, 10, 12, 16, 18, 20, 24, 30, 36$. -/
@[category test, AMS 11]
theorem isHighlyAbundant_le_36 (n : ℕ) (hn : n ≤ 36) :
    IsHighlyAbundant n ↔
      n ∈ ({1, 2, 3, 4, 6, 8, 10, 12, 16, 18, 20, 24, 30, 36} : Finset ℕ) := by
  revert n
  decide +kernel

/-- $10$ is highly abundant but not practical. -/
@[category test, AMS 11]
theorem isHighlyAbundant_ten_and_not_practical : IsHighlyAbundant 10 ∧ ¬ (10).IsPractical := by
  decide +kernel

/-- The highly abundant numbers $12, 16, 18, 20, 24, 30, 36$ are practical. -/
@[category test, AMS 11]
theorem practical_highly_abundant_small :
    (12).IsPractical ∧ (16).IsPractical ∧ (18).IsPractical ∧ (20).IsPractical ∧
      (24).IsPractical ∧ (30).IsPractical ∧ (36).IsPractical := by
  decide +kernel

/-- $5$ is not highly abundant, since $\sigma(4) = 7 > 6 = \sigma(5)$. -/
@[category test, AMS 11]
theorem not_isHighlyAbundant_five : ¬ IsHighlyAbundant 5 := by
  decide +kernel

end OeisA2093
