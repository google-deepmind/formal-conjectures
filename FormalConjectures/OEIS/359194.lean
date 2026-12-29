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
# OEIS A359194

Let $f(n)$ be the number obtained by flipping every binary digit of $3n$.
Does iterating $f$ from every positive integer eventually reach $0$?

*References:*
- [OEIS A359194](https://oeis.org/A359194)
-/

@[expose] public section

namespace OeisA359194

/-- The binary complement of $3n$. -/
def f (n : ℕ) : ℕ :=
  if n = 0 then 1 else 2 ^ (Nat.digits 2 (3 * n)).length - 1 - 3 * n

/-- Does every positive starting integer reach $0$ under iteration of $f$? -/
@[category research open, question, AMS 11 37]
theorem every_start_reaches_zero :
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, f^[k] n = 0 := by
  sorry

/-- The value at $2$ is $1$, and $2$ reaches $0$ after two iterations. -/
@[category test, AMS 11]
theorem example_two : f 2 = 1 ∧ f^[2] 2 = 0 := by
  decide

end OeisA359194
