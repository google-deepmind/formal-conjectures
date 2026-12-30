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
# OEIS A343826

A number is called an S-prime (OEIS A057948) if it is of the form $4k+1$ and is a prime in the
ring $\mathbb{Z}[i]$ of Gaussian integers (i.e., a prime $p \equiv 1 \pmod 4$). The sequence
A343826 consists of numbers that are the product of two S-primes in exactly one way. It is
unknown if there exist any numbers that are the product of two S-primes in exactly 4 ways.

*References:*
- [OEIS A343826](https://oeis.org/A343826)
-/

@[expose] public section

namespace OeisA343826

/-- A number is an S-prime if it is $1 \pmod 4$ and has no divisors $d > 1$ such that $d \equiv 1 \pmod 4$.
This corresponds to the definition of primes in $\mathbb{Z}[i]$ that are congruent to $1 \pmod 4$. -/
def IsSPrime (s : ℕ) : Prop :=
  s % 4 = 1 ∧ 1 < s ∧ ∀ d, d % 4 = 1 → 1 < d → d ∣ s → d = s

/-- Conjecture: There exists a natural number that can be expressed as a product of two S-primes
in exactly 4 ways. -/
@[category research open, AMS 11]
theorem exists_four_sprime_factorizations :
    ∃ n : ℕ, {ab : ℕ × ℕ | let (a, b) := ab; IsSPrime a ∧ IsSPrime b ∧ a ≤ b ∧ a * b = n}.ncard = 4 := by
  sorry

end OeisA343826
