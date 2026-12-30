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
# Sociable numbers

The *aliquot sum* $s(n)$ of a positive integer $n$ is the sum of its proper divisors (all positive
divisors of $n$ except $n$ itself). A positive integer $n$ is a **sociable number** of order $k$
if $k$ is the smallest positive integer with $s^k(n) = n$, where $s^k$ denotes the $k$-fold
iteration of $s$. Sociable numbers of order $1$ are the perfect numbers, and sociable numbers of
order $2$ are the amicable numbers. The first sociable sequences of order greater than $2$ were
found by Poulet in 1918: a cycle of order $5$ starting at $12496$, and a cycle of order $28$
starting at $14316$. The order-$4$ cycle starting at $1264460$ was discovered later.

No sociable number of order $3$ is known, and it is an open question whether any exist.

*References:*
- [Wikipedia, Sociable number](https://en.wikipedia.org/wiki/Sociable_number)
- [OEIS A122726](https://oeis.org/A122726) (sociable numbers of order greater than 2)
- [OEIS A072891](https://oeis.org/A072891) (sociable numbers of order 5)
- P. Poulet, Question 4865, *L'Intermédiaire des Mathématiciens* **25** (1918), 100–101.
- P. Bratley, F. Lunnon and J. McKay, *Amicable numbers and their distribution*,
  Math. Comp. **24** (1970), 431–432.
-/

@[expose] public section

open scoped ArithmeticFunction.sigma

namespace SociableNumber

/--
The *aliquot sum* $s(n)$ of $n$: the sum of the proper divisors of $n$, i.e. $\sigma(n) - n$.
-/
def aliquotSum (n : ℕ) : ℕ := σ 1 n - n

/--
A positive integer $n$ is a *sociable number of order $k$* if $k \ge 1$ is the smallest positive
integer such that applying the aliquot sum $k$ times to $n$ returns $n$.
-/
def IsSociableOfOrder (n k : ℕ) : Prop :=
  0 < n ∧ 0 < k ∧ aliquotSum^[k] n = n ∧ ∀ j : ℕ, 0 < j → j < k → aliquotSum^[j] n ≠ n

instance (n k : ℕ) : Decidable (IsSociableOfOrder n k) :=
  haveI : Decidable (0 < n ∧ 0 < k ∧ aliquotSum^[k] n = n ∧
      ∀ j ∈ Finset.Ioo 0 k, aliquotSum^[j] n ≠ n) := inferInstanceAs (Decidable (0 < n ∧ 0 < k ∧
      aliquotSum^[k] n = n ∧ ∀ j ∈ Finset.Ioo 0 k, aliquotSum^[j] n ≠ n))
  decidable_of_iff (0 < n ∧ 0 < k ∧ aliquotSum^[k] n = n ∧
    ∀ j ∈ Finset.Ioo 0 k, aliquotSum^[j] n ≠ n) (by
      simp only [IsSociableOfOrder, Finset.mem_Ioo]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, h3, fun j hj hjk => h4 j ⟨hj, hjk⟩⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, h3, fun j hj => h4 j hj.1 hj.2⟩)

/--
**Sociable numbers of order 3.** Does there exist a sociable number of order $3$? None is known.
-/
@[category research open, question, AMS 11]
theorem exists_isSociableOfOrder_three : ∃ n : ℕ, IsSociableOfOrder n 3 := by
  sorry

/-- $6$ is a sociable number of order $1$, i.e. a perfect number. -/
@[category test, AMS 11]
theorem isSociableOfOrder_six_one : IsSociableOfOrder 6 1 := by
  decide +kernel

/-- $28$ is a sociable number of order $1$, i.e. a perfect number. -/
@[category test, AMS 11]
theorem isSociableOfOrder_28_one : IsSociableOfOrder 28 1 := by
  decide +kernel

/-- $220$ is a sociable number of order $2$: $220 \mapsto 284 \mapsto 220$, an amicable pair. -/
@[category test, AMS 11]
theorem isSociableOfOrder_220_two : IsSociableOfOrder 220 2 := by
  decide +kernel

/-- A sociable number of order $1$ is not of order $2$. -/
@[category test, AMS 11]
theorem not_isSociableOfOrder_six_two : ¬ IsSociableOfOrder 6 2 := by
  decide +kernel

/--
$12496$ is a sociable number of order $5$ (Poulet, 1918):
$12496 \mapsto 14288 \mapsto 15472 \mapsto 14536 \mapsto 14264 \mapsto 12496$.
-/
@[category test, AMS 11]
theorem isSociableOfOrder_12496_five : IsSociableOfOrder 12496 5 := by
  decide +kernel

end SociableNumber
