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
# Mathoverflow 519623: Positive integer solutions to $a^{a+b}+b^{b+c}=c^{c+a}$

The question asks whether there are positive integers $a,b,c$ satisfying
$a^{a+b}+b^{b+c}=c^{c+a}$. No solution exists when $a\ge b\ge c$.

*References:*
- [mathoverflow/519623](https://mathoverflow.net/questions/519623).
- Asked by [*John1113312*](https://mathoverflow.net/users/602121/john1113312).
-/

@[expose] public section

namespace Mathoverflow519623

/-- Does the equation $a^{a+b}+b^{b+c}=c^{c+a}$ have a solution in positive integers? -/
@[category research open, question, AMS 11]
theorem mathoverflow_519623 :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      a ^ (a + b) + b ^ (b + c) = c ^ (c + a) := by
  sorry

end Mathoverflow519623
