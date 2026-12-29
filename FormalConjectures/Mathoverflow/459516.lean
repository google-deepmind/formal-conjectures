/-
Copyright 2025 The Formal Conjectures Authors.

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
# Mathoverflow 459516

The interior of Pascal's triangle consists of the binomial coefficients
$\binom{n}{k}$ with $2 \le k \le n - 2$. Does the set of these values contain three consecutive
integers $m$, $m + 1$, and $m + 2$? The three values may occur anywhere in the interior; they
need not be adjacent in the triangle.

*References:*
- [mathoverflow/459516](https://mathoverflow.net/questions/459516), asked by user
  [*Dan*](https://mathoverflow.net/users/494920/dan).
-/

@[expose] public section

namespace Mathoverflow459516

/-- The set of values in the interior of Pascal's triangle. -/
def interiorPascal : Set ℕ :=
  {v | ∃ n k : ℕ, 2 ≤ k ∧ k + 2 ≤ n ∧ v = n.choose k}

/-- Does the interior of Pascal's triangle contain three consecutive integers? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_459516 :
    ∃ m : ℕ, m ∈ interiorPascal ∧ m + 1 ∈ interiorPascal ∧ m + 2 ∈ interiorPascal := by
  sorry

end Mathoverflow459516
