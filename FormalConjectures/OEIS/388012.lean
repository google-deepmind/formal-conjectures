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
# OEIS A388012

Let $\sigma(k)$ be the sum of the divisors of $k$. Is there a positive integer $k$ with
$\sigma(k)/k = 5/3$?

*References:*
- [OEIS A388012](https://oeis.org/A388012)
-/

@[expose] public section

namespace OeisA388012

/-- Is there a positive integer whose abundancy index is $5/3$? -/
@[category research open, question, AMS 11]
theorem exists_abundancy_five_thirds :
    ∃ k : ℕ, 0 < k ∧ 3 * (∑ d ∈ k.divisors, d) = 5 * k := by
  sorry

/-- The sum of the divisors of $4$ is $7$. -/
@[category test, AMS 11]
theorem divisor_sum_four : (∑ d ∈ Nat.divisors 4, d) = 7 := by
  decide

end OeisA388012
