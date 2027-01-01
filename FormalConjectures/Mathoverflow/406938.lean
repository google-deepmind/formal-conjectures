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
# Mathoverflow 406938: The equation $a^b + b^c + c^a = d^e$

Are there pairwise distinct natural numbers $a, b, c, d, e$, all greater than $1$, such that
$a^b + b^c + c^a = d^e$? Without the distinctness requirement there are many solutions.

*References:*
- [mathoverflow/406938](https://mathoverflow.net/questions/406938)
-/

@[expose] public section

namespace Mathoverflow406938

/-- Are there pairwise distinct natural numbers $a, b, c, d, e > 1$ such that
$a^b + b^c + c^a = d^e$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_406938 :
    ∃ a b c d e : ℕ, 1 < a ∧ 1 < b ∧ 1 < c ∧ 1 < d ∧ 1 < e ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      a ^ b + b ^ c + c ^ a = d ^ e := by
  sorry

end Mathoverflow406938
