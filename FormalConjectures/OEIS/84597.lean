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
# OEIS A084597

It is conjectured that there is no natural number $k$ such that exactly one prime lies strictly
between $k^2$ and $(k + 1)^2$.

*References:*
- [OEIS A084597](https://oeis.org/A084597)
-/

@[expose] public section

namespace OeisA084597

/-- No interval between consecutive squares contains exactly one prime. -/
@[category research open, AMS 11]
theorem not_exactly_one_prime_between_squares :
    ∀ k : ℕ, ((Finset.Ioo (k ^ 2) ((k + 1) ^ 2)).filter Nat.Prime).card ≠ 1 := by
  sorry

/-- There are two primes between $1$ and $4$. -/
@[category test, AMS 11]
theorem primes_between_one_and_four :
    ((Finset.Ioo (1 ^ 2) ((1 + 1) ^ 2)).filter Nat.Prime).card = 2 := by
  decide

end OeisA084597
