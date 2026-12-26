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
# Mathoverflow 516653: Distinct integer solutions to $a^c+c^b+b^c=c^a+a^b+b^a$

The source asks for a proof, or a reference, concerning the non-existence of pairwise distinct
integers $a,b,c\ge2$ satisfying $a^c+c^b-b^a=c^a-b^c+a^b$. Moving the negative terms gives the
equivalent equation $a^c+c^b+b^c=c^a+a^b+b^a$. The underlying existence question is recorded
here.

*References:*
- [mathoverflow/516653](https://mathoverflow.net/questions/516653).
- Asked by [*John1113312*](https://mathoverflow.net/users/602121/john1113312).
-/

@[expose] public section

namespace Mathoverflow516653

/-- Are there pairwise distinct integers $a,b,c\ge2$ such that
$a^c+c^b+b^c=c^a+a^b+b^a$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_516653 :
    ∃ a b c : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      a ^ c + c ^ b + b ^ c = c ^ a + a ^ b + b ^ a := by
  sorry

end Mathoverflow516653
