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
# Five families around a well

Brown and Crawford ask about a common divisor in a rope-length problem with $n$ families.
We write $m = n + 1$, so the exceptional case of eight families has index $9$.

*References:*
- E. Brown and M. Crawford, Five Families Around a Well: A New Look at an Old Problem,
  [article](https://personal.math.vt.edu/ezbrown/doc/five_families_cmj.pdf#page=6),
  College Math. J. 49 (2018), 162–168, p. 166, after Theorem 2.
- [Forgotten open questions](https://hexagonmath.org/pdf/2612.07480v1#page=4), question 1.
-/

@[expose] public section

namespace FiveFamiliesAroundAWell

/-- The gcd of the derangement number $D_m$ and $m! + (-1)^m$. -/
def wellGcd (m : ℕ) : ℕ :=
  Nat.gcd (numDerangements m) (if m % 2 = 0 then m.factorial + 1 else m.factorial - 1)

@[category test, AMS 5 11]
theorem wellGcd_two : wellGcd 2 = 1 := by decide

@[category test, AMS 5 11]
theorem wellGcd_six : wellGcd 6 = 1 := by decide

@[category test, AMS 5 11]
theorem wellGcd_nine : wellGcd 9 = 11 := by decide

/-- For $m \ge 2$, is $9$ the only index at which $D_m$ and $m! + (-1)^m$ have a
common divisor greater than $1$? -/
@[category research open, question, AMS 5 11]
theorem unique_exception : ∀ m : ℕ, 2 ≤ m → m ≠ 9 → wellGcd m = 1 := by
  sorry

end FiveFamiliesAroundAWell
