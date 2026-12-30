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
# OEIS A130588

Integers $n$ which are not the sum of a 3-almost prime and a prime. A 3-almost prime is
defined as a natural number with exactly three prime factors (counting multiplicity).
The sequence is conjectured to be finite.

*References:*
- [OEIS A130588](https://oeis.org/A130588)
-/

@[expose] public section

namespace OeisA130588

/-- A natural number is 3-almost prime if it is the product of exactly three primes. -/
def Is3AlmostPrime (m : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ m = p * q * r

/--
The set of integers that are not the sum of a prime and a 3-almost prime is finite.
-/
@[category research open, AMS 11]
theorem conjecture_oeis_a130588_finite :
    Set.Finite {n : ℕ | ¬ ∃ p m : ℕ, p.Prime ∧ Is3AlmostPrime m ∧ n = p + m} := by
  sorry

end OeisA130588
