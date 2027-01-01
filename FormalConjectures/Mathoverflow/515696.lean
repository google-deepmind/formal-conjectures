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
# Nonvanishing of a coefficient of $(1-x)^A(1+x)^B$

*References:*
- [John C, MathOverflow 515696](https://mathoverflow.net/questions/515696)
-/

@[expose] public section

namespace Mathoverflow515696

/-- The signed binomial convolution giving the coefficient of $x^k$. -/
def coeff (A B k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℤ) ^ j * A.choose j * B.choose (k - j)

@[category test, AMS 5]
theorem boundary : coeff 9 18 9 = -1709 := by decide +kernel

/--
The final, symmetry-reduced conjecture of John C. In this range the normalizing
factor $\binom{A+B}{k}$ in the hypergeometric formulation is nonzero.
-/
@[category research open, AMS 5]
theorem coeff_ne_zero (A B k : ℕ) (hA : 9 ≤ A) (hk : A ≤ k) (h : 2 * k + 9 ≤ A + B) :
    coeff A B k ≠ 0 := by
  sorry

end Mathoverflow515696
