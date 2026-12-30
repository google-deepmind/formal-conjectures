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
# Mathoverflow 503999: Palindromic products of consecutive primes

The products $7 \cdot 11 \cdot 13 = 1001$, $5 \cdot 7 \cdot 11 \cdot 13 = 5005$, and
$7 \cdot 11 \cdot 13 \cdot 17 \cdot 19 = 323323$ are decimal palindromes. The conjecture is that
these are the only decimal palindromes that are products of three or more consecutive primes.

*References:*
- [mathoverflow/503999](https://mathoverflow.net/questions/503999).
- [OEIS A169829](https://oeis.org/A169829).
- Asked by [*Gol Den Goi*](https://mathoverflow.net/users/578791/gol-den-goi).
-/

@[expose] public section

namespace Mathoverflow503999

/-- The product of $k$ consecutive primes, starting at the prime of index $n$, where index $0$
denotes the prime $2$. -/
noncomputable def consecutivePrimeProduct (n k : ℕ) : ℕ :=
  ∏ j ∈ Finset.range k, Nat.nth Nat.Prime (n + j)

/-- The only decimal palindromes that are products of $k \ge 3$ consecutive primes are
$1001$, $5005$, and $323323$. -/
@[category research open, AMS 11]
theorem mathoverflow_503999 :
    ∀ n k : ℕ, 3 ≤ k →
      (Nat.digits 10 (consecutivePrimeProduct n k)).reverse =
        Nat.digits 10 (consecutivePrimeProduct n k) →
      consecutivePrimeProduct n k = 1001 ∨ consecutivePrimeProduct n k = 5005 ∨
        consecutivePrimeProduct n k = 323323 := by
  sorry

end Mathoverflow503999
