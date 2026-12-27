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
# Composite solutions of the Wieferich congruence

A Wieferich prime is a prime $p$ such that $p^2 \mid 2^{p-1} - 1$. The same congruence can be
asked of composite numbers. A composite $c > 1$ with $c^2 \mid 2^{c-1} - 1$ is called a
base-$2$ Wieferich pseudoprime. Wikipedia's list of unsolved problems in mathematics asks whether
any such composite exists, and OEIS A001220 records the conjecture of Thomas Ordowski (2016) that
every integer $n > 1$ with $n^2 \mid 2^{n-1} - 1$ is a Wieferich prime. No base-$2$ Wieferich
pseudoprime is known.

Any composite solution must be odd, must be a base-$2$ Fermat pseudoprime, and must have only
Wieferich primes as prime factors.

*References:*
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Prime_numbers)
- [OEIS A001220](https://oeis.org/A001220), comment of Thomas Ordowski, Dec 21 2016
-/

@[expose] public section

namespace WieferichPseudoprime

/--
Is there a composite number $c$ such that $c^2 \mid 2^{c-1} - 1$?
-/
@[category research open, question, AMS 11]
theorem exists_composite_wieferich_pseudoprime :
    ∃ c : ℕ, 1 < c ∧ ¬ c.Prime ∧ c ^ 2 ∣ 2 ^ (c - 1) - 1 := by
  sorry

/-- Sanity check: the Wieferich prime $1093$ satisfies $1093^2 \mid 2^{1092} - 1$. -/
@[category test, AMS 11]
theorem wieferich_1093 : 1093 ^ 2 ∣ 2 ^ (1093 - 1) - 1 := by
  rw [← Nat.modEq_iff_dvd' Nat.one_le_two_pow]
  decide +kernel

/-- Sanity check: $341 = 11 \cdot 31$ is a base-$2$ Fermat pseudoprime, but
$341^2 \nmid 2^{340} - 1$. -/
@[category test, AMS 11]
theorem not_wieferich_pseudoprime_341 : ¬ (341 ^ 2 ∣ 2 ^ (341 - 1) - 1) := by
  decide +kernel

end WieferichPseudoprime
