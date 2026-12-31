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
# Mathoverflow 334687: Numbers dividing the ternary interpretation of their binary digits

For a natural number $x$, let $f(x)$ be the number obtained by writing $x$ in base $2$ and
interpreting the same digits in base $3$. For example, $5 = 101_2$ and $f(5) = 101_3 = 10$.
This file asks whether there are infinitely many positive $x$ dividing $f(x)$, and whether
there are infinitely many odd such $x$.

*References:*
- [mathoverflow/334687](https://mathoverflow.net/questions/334687).
- [OEIS A062845](https://oeis.org/A062845).
- Asked by [*Dimiter Skordev*](https://mathoverflow.net/users/28215/dimiter-skordev).
-/

@[expose] public section

namespace Mathoverflow334687

/-- The natural number whose base-$3$ representation is the binary representation of $x$. -/
def binaryToTernary (x : ℕ) : ℕ :=
  Nat.ofDigits 3 (Nat.digits 2 x)

/-- The binary representation of $5$, interpreted in base $3$, gives $10$. -/
@[category test, AMS 11]
theorem binaryToTernary_five : binaryToTernary 5 = 10 := by
  decide

/-- Are there infinitely many positive integers $x$ such that $x$ divides $f(x)$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_334687 :
    {x : ℕ | 0 < x ∧ x ∣ binaryToTernary x}.Infinite := by
  sorry

/-- Are there infinitely many odd positive integers $x$ such that $x$ divides $f(x)$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_334687.variants.odd :
    {x : ℕ | 0 < x ∧ Odd x ∧ x ∣ binaryToTernary x}.Infinite := by
  sorry

end Mathoverflow334687
