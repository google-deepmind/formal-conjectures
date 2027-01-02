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
# OEIS A247068

Primes whose base-2 expansion has no two consecutive 1's (also known as Fibbinary primes).
It is conjectured that there are infinitely many such primes.

*References:*
- [OEIS A247068](https://oeis.org/A247068)
-/

@[expose] public section

namespace OeisA247068

/--
There are infinitely many primes whose binary expansion has no two consecutive 1's.
-/
@[category research open, AMS 11]
theorem infinite_primes_no_consecutive_binary_ones :
    {p : ℕ | Nat.Prime p ∧ Nat.land p (p / 2) = 0}.Infinite := by
  sorry

end OeisA247068
