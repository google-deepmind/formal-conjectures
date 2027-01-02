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
# OEIS A337252

Digits of 2^n can be rearranged with no leading zeros to form t^2, for t not a
power of 2. It is conjectured that all sufficiently large even numbers n
satisfy this property.

*References:*
- [OEIS A337252](https://oeis.org/A337252)
-/

@[expose] public section

namespace OeisA337252

/--
A number `a` is a digit rearrangement of `b` if their base-10 digits are a 
permutation of each other.
-/
def IsRearrangement (a b : ℕ) : Prop :=
  (Nat.digits 10 a).Perm (Nat.digits 10 b)

/--
It is conjectured that for all sufficiently large even integers `n`, the 
digits of 2^n can be rearranged to form a square `t^2` where `t` is not 
a power of 2.
-/
@[category research open, AMS 11]
theorem eventually_even_rearrangement : 
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → 
      ∃ t : ℕ, (IsRearrangement (2 ^ n) (t ^ 2)) ∧ ¬ ∃ e : ℕ, t = 2 ^ e := by
  sorry

end OeisA337252
