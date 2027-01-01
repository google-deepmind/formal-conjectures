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
# Six decimal palindromes in geometric progression

*References:*
- [Douglas S. Stones, MathOverflow 111505](https://mathoverflow.net/questions/111505)
-/

@[expose] public section

namespace Mathoverflow111505

/--
Can six positive decimal palindromes form a geometric progression with an
integer ratio at least two? The starting value is unrestricted apart from
positivity. A ratio of eleven starting at one gives five such terms.
-/
@[category research open, question, AMS 11]
theorem six_palindromes :
    ∃ a n : ℕ, 0 < a ∧ 2 ≤ n ∧ ∀ i : ℕ, i ≤ 5 →
      Nat.digits 10 (a * n ^ i) = (Nat.digits 10 (a * n ^ i)).reverse := by
  sorry

end Mathoverflow111505
