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
# OEIS A399724

Multiples of 4 that are not the sum of four (not necessarily distinct) twin prime pairs.
A twin prime pair $(p, p+2)$ contributes $p + (p+2) = 2p+2$.
It is conjectured that this sequence is finite.

*References:*
- [OEIS A399724](https://oeis.org/A399724)
-/

@[expose] public section

namespace OeisA399724

/-- A natural number `N` is the sum of four (not necessarily distinct) twin prime pairs
if there exist twin prime pairs `(p, p+2)`, `(q, q+2)`, `(r, r+2)`, and `(s, s+2)`
such that `N = (2*p+2) + (2*q+2) + (2*r+2) + (2*s+2)`. -/
def IsSumOfFourTwinPairs (N : ℕ) : Prop :=
  ∃ p q r s : ℕ,
    Nat.Prime p ∧ Nat.Prime (p + 2) ∧
    Nat.Prime q ∧ Nat.Prime (q + 2) ∧
    Nat.Prime r ∧ Nat.Prime (r + 2) ∧
    Nat.Prime s ∧ Nat.Prime (s + 2) ∧
    N = (2 * p + 2) + (2 * q + 2) + (2 * r + 2) + (2 * s + 2)

/-- The set of multiples of 4 that are not the sum of four twin prime pairs is finite. -/
@[category research open, AMS 11]
theorem oeis_A399724_finite :
    Set.Finite {N : ℕ | 4 ∣ N ∧ ¬ IsSumOfFourTwinPairs N} := by
  sorry

end OeisA399724
