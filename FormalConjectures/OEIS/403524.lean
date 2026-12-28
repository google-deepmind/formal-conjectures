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
# Sums of offsets dividing earlier terms

*References:*
- [A403524](https://oeis.org/A403524)
-/

@[expose] public section

namespace OeisA403524

/-- Entry $n$ tests the offset $d$ against the entry at $n-d$.
We extend the sequence by zero at index zero. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => ∑ d ∈ Finset.range (n + 2),
      if h : 0 < d then (if d ∣ a (n + 2 - d) then d else 0) else 0
termination_by n => n
decreasing_by omega

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 4 := by decide +kernel

/--
"Conjecture: other than 2 which appears as a(1) and cannot appear otherwise,
each positive number appears infinitely many times."
-/
@[category research open, AMS 11]
theorem occurrences :
    {n | 0 < n ∧ a n = 2} = {1} ∧
    ∀ k : ℕ, 0 < k → k ≠ 2 → {n | 0 < n ∧ a n = k}.Infinite := by
  sorry

end OeisA403524
