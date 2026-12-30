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

/-! # Cullen Primes

References:
* [Wikipedia/Cullen number](https://en.wikipedia.org/wiki/Cullen_number#Cullen_primes)
* [OEIS A002064](https://oeis.org/A002064)

-/

@[expose] public section

namespace CullenPrimes

/-- There are infinitely many prime numbers of the form $k \cdot 2^k + 1$ for $k > 0$. -/
@[category research open, AMS 11]
theorem infinitely_many_cullen_primes : {k : ℕ | 0 < k ∧ Nat.Prime (k * 2 ^ k + 1)}.Infinite := by
  sorry

end CullenPrimes
