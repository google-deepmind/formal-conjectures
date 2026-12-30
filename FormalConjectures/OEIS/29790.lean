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
# OEIS A029790

Numbers `k` such that none of the digits of `k` appear in `k^2` or `k^3`.
It is conjectured that there are at most 27 such numbers.

*References:*
- [OEIS A029790](https://oeis.org/A029790)
-/

@[expose] public section

namespace OeisA029790

/-- A number `k` is "Good" if none of the digits of `k` appear in `k^2` or `k^3`. -/
def Good (k : ℕ) : Prop :=
  0 < k ∧ ∀ d, d ∈ (k.digits 10) → d ∉ (k^2).digits 10 ∧ d ∉ (k^3).digits 10

/--
There are fewer than 28 positive integers `k` such that none of the
digits of `k` appear in the decimal representations of `k^2` and `k^3`.
-/
@[category research open, AMS 11]
theorem fewer_than_28_digit_avoiding :
    ∃ (s : Finset ℕ), (∀ k, k ∈ s ↔ Good k) ∧ s.card < 28 := by
  sorry

end OeisA029790
