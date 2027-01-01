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
# Mathoverflow 170350: Sums of consecutive primes equal to the product of the endpoints

This file asks whether there are infinitely many pairs of primes $p < q$ such that the sum of
all primes from $p$ to $q$ equals $p q$. Examples include $(2,5)$, $(3,13)$, and $(5,31)$.

*References:*
- [mathoverflow/170350](https://mathoverflow.net/questions/170350).
- Asked by [*Shivam Patel*](https://mathoverflow.net/users/40992/shivam-patel).
-/

@[expose] public section

namespace Mathoverflow170350

/-- The pair $(p,q)$ consists of primes $p < q$, and the sum of all primes between $p$ and $q$,
inclusive, equals $p q$. -/
def IsGoodPair (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧
    ∑ r ∈ (Finset.Icc p q).filter Nat.Prime, r = p * q

/-- Are there infinitely many pairs of primes $p < q$ such that the sum of all primes from
$p$ to $q$ equals $p q$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_170350 :
    {pq : ℕ × ℕ | IsGoodPair pq.1 pq.2}.Infinite := by
  sorry

end Mathoverflow170350
