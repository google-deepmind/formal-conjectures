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
# Mathoverflow 393461: Highly composite numbers and record aliquot sums

A positive integer $n$ is highly composite if it has more divisors than every smaller positive
integer. The aliquot sum of $n$ is the sum of its positive divisors other than $n$ itself.
This file asks whether every highly composite number has a strictly greater aliquot sum than
every smaller positive integer.

*References:*
- [mathoverflow/393461](https://mathoverflow.net/questions/393461).
- [OEIS A002182](https://oeis.org/A002182).
- [OEIS A034090](https://oeis.org/A034090).
- Asked by [*Nandakumar R*](https://mathoverflow.net/users/142600/nandakumar-r).
-/

@[expose] public section

namespace Mathoverflow393461

/-- $n$ is a highly composite number: a positive integer with more divisors than every smaller
positive integer. -/
def IsHighlyComposite (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m < n → m.divisors.card < n.divisors.card

/-- The aliquot sum of $n$, the sum of the positive divisors of $n$ other than $n$. -/
def aliquotSum (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d

/-- Does every highly composite number have a strictly greater aliquot sum than every smaller
positive integer? -/
@[category research open, question, AMS 11]
theorem mathoverflow_393461 :
    ∀ n : ℕ, IsHighlyComposite n →
      ∀ m : ℕ, 0 < m → m < n → aliquotSum m < aliquotSum n := by
  sorry

end Mathoverflow393461
