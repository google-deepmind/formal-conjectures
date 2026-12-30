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
# OEIS A064807

This file considers the sequence of numbers divisible by their digital root.
The digital root of $n$ is defined as 0 if $n=0$, and $1 + ((n-1) \pmod 9)$ otherwise.
It is conjectured that every $k$-multiply perfect number belongs to this sequence.

*References:*
- [OEIS A064807](https://oeis.org/A064807)
-/

@[expose] public section

namespace OeisA064807

/-- The digital root of a natural number `n`. -/
def digitalRoot (n : ℕ) : ℕ :=
  if n = 0 then 0 else 1 + (n - 1) % 9

/-- Test that the digital root of 6 is 6. -/
@[category test, AMS 11]
theorem test_digitalRoot_6 : digitalRoot 6 = 6 := by
  simp [digitalRoot]

/-- Test that the digital root of 28 is 1. -/
@[category test, AMS 11]
theorem test_digitalRoot_28 : digitalRoot 28 = 1 := by
  simp [digitalRoot]

/--
Conjecture: All k-multiply perfect numbers are divisible by their digital root.
A number is k-multiply perfect if the sum of its divisors is equal to k*n.
-/
@[category research open, AMS 11]
theorem k_multiply_perfect_divisible_by_digitalRoot :
    ∀ n : ℕ, 0 < n → (∃ k : ℕ, (Finset.sum (Nat.divisors n) id) = k * n) →
      (digitalRoot n) ∣ n := by
  sorry

end OeisA064807
