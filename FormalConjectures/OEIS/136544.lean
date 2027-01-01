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
# OEIS A136544

Numbers $k$ such that $\phi(k) + \sigma(k) = \text{rev}(k) + 3$, where $\text{rev}(k)$ is the decimal
reversal of $k$. It is conjectured that 3 is the only prime term in the sequence.

*References:*
- [OEIS A136544](https://oeis.org/A136544)
-/

@[expose] public section

namespace OeisA136544

/-- Decimal reversal of a natural number. -/
def rev (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- The property defining the sequence A136544: $\phi(n) + \sigma(n) = \text{rev}(n) + 3$. -/
def isA136544 (n : ℕ) : Prop :=
  Nat.totient n + (Finset.sum (Nat.divisors n) id) = rev n + 3

/-- 
Conjecture: 3 is the only prime term in the sequence A136544.
Formally, for all prime $p$, if $p$ satisfies the A136544 property, then $p = 3$.
-/
@[category research open, AMS 11]
theorem only_prime_is_three : ∀ p : ℕ, Nat.Prime p → isA136544 p → p = 3 := by
  sorry

end OeisA136544
