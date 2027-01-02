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
# OEIS A372680

It is unknown whether there are infinitely many integers $k$ such that $2^k$ contains all powers
of 2 not exceeding $k$ as substrings in decimal representation.

*References:*
- [OEIS A372680](https://oeis.org/A372680)
-/

@[expose] public section

namespace OeisA372680

/-- It is unknown whether there are infinitely many integers $k$ such that $2^k$ contains all
powers of 2 not exceeding $k$ as substrings in decimal representation. -/
@[category research open, AMS 11]
theorem infinite_substring_powers :
    {k : ℕ | ∀ e : ℕ, 2 ^ e ≤ k → (Nat.digits 10 (2 ^ e)).IsInfix (Nat.digits 10 (2 ^ k))}.Infinite := by
  sorry

end OeisA372680
