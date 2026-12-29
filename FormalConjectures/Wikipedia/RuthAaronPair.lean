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
# Ruth–Aaron pairs

A **Ruth–Aaron pair** is a pair of consecutive integers $(n, n + 1)$ for which the sums of the
prime factors are equal. There are two versions, depending on whether repeated prime factors are
counted with multiplicity. Counting distinct prime factors, the first pairs are
$(5, 6)$, $(24, 25)$, $(49, 50)$, $(77, 78)$ (`OEIS A006145`); counting with multiplicity, they are
$(5, 6)$, $(8, 9)$, $(15, 16)$, $(77, 78)$ (`OEIS A039752`).

Ruth–Aaron pairs have density zero (Erdős–Pomerance, 1978). Schinzel's hypothesis H would imply
that there are infinitely many Ruth–Aaron pairs counted with multiplicity, but the infinitude of
either kind of Ruth–Aaron pair is open.

*References:*
- [Wikipedia: Ruth–Aaron pair](https://en.wikipedia.org/wiki/Ruth%E2%80%93Aaron_pair)
- [OEIS A006145](https://oeis.org/A006145)
- [OEIS A039752](https://oeis.org/A039752)
- C. Pomerance, *Ruth–Aaron numbers revisited*, Paul Erdős and his Mathematics (Budapest, 1999),
  Bolyai Soc. Math. Stud. 11, 2002, 567–579.
-/

@[expose] public section

namespace RuthAaronPair

/-- The sum of the distinct prime factors of $n$. -/
def sumDistinctPrimeFactors (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, p

/-- The sum of the prime factors of $n$, counted with multiplicity. -/
def sumPrimeFactors (n : ℕ) : ℕ :=
  n.primeFactorsList.sum

/--
**Ruth–Aaron pairs (distinct prime factors).** Are there infinitely many $n$ such that $n$ and
$n + 1$ have the same sum of distinct prime factors?
-/
@[category research open, question, AMS 11]
theorem ruth_aaron_pairs_infinite :
    {n : ℕ | 0 < n ∧ sumDistinctPrimeFactors n = sumDistinctPrimeFactors (n + 1)}.Infinite := by
  sorry

/--
**Ruth–Aaron pairs (prime factors with multiplicity).** Are there infinitely many $n$ such that
$n$ and $n + 1$ have the same sum of prime factors counted with multiplicity?
-/
@[category research open, question, AMS 11]
theorem ruth_aaron_pairs_infinite.variants.multiplicity :
    {n : ℕ | 0 < n ∧ sumPrimeFactors n = sumPrimeFactors (n + 1)}.Infinite := by
  sorry

/-- $(5, 6)$ is a Ruth–Aaron pair for both counts: $5 = 5$ and $2 + 3 = 5$. -/
@[category test, AMS 11]
theorem ruth_aaron_five :
    sumDistinctPrimeFactors 5 = sumDistinctPrimeFactors 6 ∧
      sumPrimeFactors 5 = sumPrimeFactors 6 := by
  decide +kernel

/-- $(8, 9)$ is a Ruth–Aaron pair only when multiplicity is counted: $2 + 2 + 2 = 3 + 3$, but the
distinct prime factors are $2$ and $3$. -/
@[category test, AMS 11]
theorem ruth_aaron_eight :
    sumPrimeFactors 8 = sumPrimeFactors 9 ∧
      sumDistinctPrimeFactors 8 ≠ sumDistinctPrimeFactors 9 := by
  decide +kernel

/-- $(24, 25)$ is a Ruth–Aaron pair only for distinct prime factors: $2 + 3 = 5$, but
$2 + 2 + 2 + 3 = 11 \ne 10 = 5 + 5$. -/
@[category test, AMS 11]
theorem ruth_aaron_twentyfour :
    sumDistinctPrimeFactors 24 = sumDistinctPrimeFactors 25 ∧
      sumPrimeFactors 24 ≠ sumPrimeFactors 25 := by
  decide +kernel

/-- $(714, 715)$ is a Ruth–Aaron pair for both counts:
$2 + 3 + 7 + 17 = 29 = 5 + 11 + 13$. -/
@[category test, AMS 11]
theorem ruth_aaron_714 :
    sumDistinctPrimeFactors 714 = sumDistinctPrimeFactors 715 ∧
      sumPrimeFactors 714 = sumPrimeFactors 715 := by
  decide +kernel

/-- The Ruth–Aaron pairs below $100$ counted with multiplicity are exactly
$(5, 6)$, $(8, 9)$, $(15, 16)$ and $(77, 78)$ (`OEIS A039752`). -/
@[category test, AMS 11]
theorem ruth_aaron_multiplicity_below_hundred :
    (Finset.Ico 1 100).filter (fun n => sumPrimeFactors n = sumPrimeFactors (n + 1)) =
      {5, 8, 15, 77} := by
  decide +kernel

/-- The Ruth–Aaron pairs below $100$ counted without multiplicity are exactly
$(5, 6)$, $(24, 25)$, $(49, 50)$ and $(77, 78)$ (`OEIS A006145`). -/
@[category test, AMS 11]
theorem ruth_aaron_distinct_below_hundred :
    (Finset.Ico 1 100).filter
      (fun n => sumDistinctPrimeFactors n = sumDistinctPrimeFactors (n + 1)) =
      {5, 24, 49, 77} := by
  decide +kernel

end RuthAaronPair
