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
# The Swap Right sequence

*References:*
- [A402410](https://oeis.org/A402410)
-/

@[expose] public section

namespace OeisA402410

/-- The arrangement after $n$ swaps, with a fixed dummy entry at index zero. -/
def arrangement : ℕ → ℕ → ℕ
  | 0 => id
  | n + 1 =>
    let f := arrangement n
    f ∘ Equiv.swap (n + 1) (n + 1 + f (n + 2))

/-- Read the entry at position $n$ immediately after the $n$-th swap. -/
def a (n : ℕ) : ℕ := arrangement n n

@[category test, AMS 11]
theorem a_1 : a 1 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 11 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 8 := by decide +kernel

/--
"Conjecture: a(n) is a permutation of the positive integers, although some small
integers appear very late."
-/
@[category research open, AMS 11]
theorem bijective_on_positive : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OeisA402410
