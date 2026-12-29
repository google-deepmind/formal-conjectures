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
# Mathoverflow 513347

Are there infinitely many primes of the form $x^4 + y^4$ where $x, y$ are rational numbers?

*References:*
- [mathoverflow/513347](https://mathoverflow.net/questions/513347)
-/

@[expose] public section

namespace Mathoverflow513347

/--
Are there infinitely many primes of the form $x^4 + y^4$ for $x, y \in \mathbb{Q}$?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_513347 :
  Set.Infinite {p : ℕ | Nat.Prime p ∧ ∃ x y : ℚ, (p : ℚ) = x ^ 4 + y ^ 4 } := by
  sorry

end Mathoverflow513347
