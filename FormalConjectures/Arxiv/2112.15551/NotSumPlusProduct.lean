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
# Which numbers are not the sum plus the product of three positive integers?

*Reference:* [arXiv:2112.15551](https://arxiv.org/abs/2112.15551)
**Which numbers are not the sum plus the product of three positive integers?**
by *Brian Conrey, Neil Shah*
-/

@[expose] public section

namespace Arxiv.«2112.15551»

/--
The set of positive integers $n$ that cannot be written as $x + y + z + xyz$ with $x, y, z$
positive integers (OEIS A350535).
-/
def NotSumPlusProduct : Set ℕ :=
  {n | 0 < n ∧ ¬ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z + x * y * z = n}

/--
**Conjecture** (Conrey, Shah). There are infinitely many positive integers $n$ that are not the
sum plus the product of three positive integers, that is, $R_3(n) = 0$ infinitely often.
-/
@[category research open, AMS 11]
theorem not_sum_plus_product_infinite : NotSumPlusProduct.Infinite := by
  sorry

end Arxiv.«2112.15551»
