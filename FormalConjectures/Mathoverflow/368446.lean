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
# Mathoverflow 368446: Sums of the first $n$ cubes that are sums of two positive cubes

The sum of the first $n$ cubes is the square of the $n$th triangular number. For example,
the sum of the first two cubes is $1^3+2^3$. This file asks whether the sum of the first $n$
cubes can be written as a sum of two positive cubes for infinitely many $n$.

*References:*
- [mathoverflow/368446](https://mathoverflow.net/questions/368446).
- [OEIS A269839](https://oeis.org/A269839).
- Asked by [*Alkan*](https://mathoverflow.net/users/161528/alkan).
-/

@[expose] public section

namespace Mathoverflow368446

/-- Are there infinitely many positive integers $n$ such that
$\sum_{k=1}^n k^3=x^3+y^3$ for some positive integers $x$ and $y$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_368446 :
    {n : ℕ | 0 < n ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
      ∑ k ∈ Finset.Icc 1 n, k ^ 3 = x ^ 3 + y ^ 3}.Infinite := by
  sorry

end Mathoverflow368446
