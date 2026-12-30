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
# OEIS A362843

A362843 lists the natural numbers $n$ that equal the sum of their decimal digits,
read from left to right, raised to the successive odd powers $1, 3, 5, \ldots$.
For example, $463 = 4^1 + 6^3 + 3^5$. It is unknown whether this sequence is finite.

*References:*
- [OEIS A362843](https://oeis.org/A362843)
-/

@[expose] public section

namespace OeisA362843

/-- The decimal digits of $n$, written from most significant to least significant. -/
def leftDigits (n : ℕ) : List ℕ := (Nat.digits 10 n).reverse

/-- The sum of the left-to-right decimal digits of $n$, raised to the odd powers
$1, 3, 5, \ldots$ in that order. -/
def oddPowerDigitSum (n : ℕ) : ℕ :=
  ((leftDigits n).zipIdx.map fun (d, i) => d ^ (2 * i + 1)).sum

/-- The set of natural numbers equal to the sum of their decimal digits raised to
successive odd powers, read from left to right. -/
def A362843_set : Set ℕ := {n | n = oddPowerDigitSum n}

/-- It is unknown whether only finitely many natural numbers equal the sum of their
decimal digits raised to successive odd powers. -/
@[category research open, AMS 11]
theorem finite_digit_odd_powers : A362843_set.Finite := by
  sorry

/-- $463 = 4^1 + 6^3 + 3^5$. -/
@[category test, AMS 11]
theorem example_463 : 463 ∈ A362843_set := by
  change 463 = oddPowerDigitSum 463
  decide

end OeisA362843
