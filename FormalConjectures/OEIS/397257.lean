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
# Fixed points of the sum of divisor digit products

For each positive integer $n$, multiply the decimal digits of each positive divisor of $n$
and add the products. The sequence lists the values of $n$ for which this sum equals $n$.

*References:*
- [A397257](https://oeis.org/A397257)
- [A093811](https://oeis.org/A093811)
-/

@[expose] public section

namespace OeisA397257

/-- The sum of the decimal digit products of all positive divisors of $n$. -/
def sumOfDigitProducts (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, (Nat.digits 10 d).prod

/-- A positive fixed point of the divisor sum. The divisor set at $0$ is empty. -/
def A (n : ℕ) : Prop := 0 < n ∧ sumOfDigitProducts n = n

instance (n : ℕ) : Decidable (A n) := by
  unfold A
  infer_instance

@[category test, AMS 11]
theorem a_1 : A 1 := by decide +kernel

@[category test, AMS 11]
theorem a_14 : A 14 := by decide +kernel

@[category test, AMS 11]
theorem a_27 : A 27 := by decide +kernel

@[category test, AMS 11]
theorem a_156 : A 156 := by decide +kernel

@[category test, AMS 11]
theorem a_196 : A 196 := by decide +kernel

@[category test, AMS 11]
theorem a_0 : ¬ A 0 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : ¬ A 2 := by decide +kernel

@[category test, AMS 11]
theorem sum_of_digit_products_zero : sumOfDigitProducts 0 = 0 := by
  simp [sumOfDigitProducts]

/-- The divisors of $10$ contribute $1+2+5+1\cdot 0$. -/
@[category test, AMS 11]
theorem sum_of_digit_products_ten : sumOfDigitProducts 10 = 8 := by decide +kernel

/--
"We conjecture that there are no further terms, but we don't have a formal proof yet."
- M. F. Hasler, Jul 07 2026

The listed fixed points are $1,14,27,156,196$.
-/
@[category research open, AMS 11]
theorem fixed_points (n : ℕ) :
    A n ↔ n = 1 ∨ n = 14 ∨ n = 27 ∨ n = 156 ∨ n = 196 := by
  sorry

end OeisA397257
