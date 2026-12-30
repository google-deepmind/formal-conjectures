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
# OEIS A257760

Let $n$ be a positive integer. Let $D(n)$ be the product of the decimal
digits of $n$. We are interested in the set of positive integers $n$ such
that $0$ is not among the digits of $n$ and $D(n) = D(n^2)$. It is
conjectured that there are infinitely many such integers.

*References:*
- [OEIS A257760](https://oeis.org/A257760)
-/

@[expose] public section

namespace OeisA257760

/--
The product of the decimal digits of a natural number $n$ in base 10.
-/
def digitProd (n : ℕ) : ℕ := (Nat.digits 10 n).prod

/--
A natural number $n$ is zeroless if it is positive and zero is not among
the decimal digits of $n$.
-/
def isZeroless (n : ℕ) : Prop := 0 < n ∧ 0 ∉ Nat.digits 10 n

/--
The set of positive integers $n$ such that $n$ is zeroless and the product
of the decimal digits of $n$ equals the product of the decimal digits of $n^2$.
-/
def A257760_set : Set ℕ := {n | isZeroless n ∧ digitProd n = digitProd (n ^ 2)}

/--
It is conjectured that the set of positive integers $n$ such that $n$ is
zeroless and the product of the decimal digits of $n$ equals the product of
the decimal digits of $n^2$ is infinite.
-/
@[category research open, AMS 11]
theorem infinite_zeroless_digit_product : Set.Infinite A257760_set := by
  sorry

/--
Verification that 1 is an element of the sequence: digits are [1], 1^2=1, 
digits [1], product 1 = 1.
-/
@[category test, AMS 11]
theorem example_one : 1 ∈ A257760_set := by
  simp [A257760_set, isZeroless, digitProd]

end OeisA257760
