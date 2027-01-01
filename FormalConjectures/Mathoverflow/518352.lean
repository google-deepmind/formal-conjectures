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
# Mathoverflow 518352: Eventually smaller sequences without three-term arithmetic progressions

Let $A = \{a_1 < a_2 < \cdots\}$ be an infinite set of positive integers containing no nontrivial
three-term arithmetic progression. Does there always exist another such set
$B = \{b_1 < b_2 < \cdots\}$ with $b_n < a_n$ for all sufficiently large $n$?

*References:*
- [mathoverflow/518352](https://mathoverflow.net/questions/518352).
- Asked by [*Adam Rubinson*](https://mathoverflow.net/users/604446/adam-rubinson).
-/

@[expose] public section

namespace Mathoverflow518352

/-- Does every infinite set of positive integers without nontrivial three-term arithmetic
progressions admit another such set whose increasing enumeration is eventually strictly smaller
term by term? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_518352 :
    ∀ A : Set ℕ, A ⊆ {x | 0 < x} → A.Infinite → ThreeAPFree A →
      ∃ B : Set ℕ, B ⊆ {x | 0 < x} ∧ B.Infinite ∧ ThreeAPFree B ∧
        ∀ᶠ n in Filter.atTop, Nat.nth (· ∈ B) n < Nat.nth (· ∈ A) n := by
  sorry

end Mathoverflow518352
