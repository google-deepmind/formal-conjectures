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
# Prime extensions by leftmost digit insertion

Start at $a(1)=2$. Insert a decimal digit at the leftmost position that gives a
prime, breaking ties by the smallest digit. A leading zero is forbidden.
Stop when there is no such insertion.

*References:*
- [A397083](https://oeis.org/A397083)
-/

@[expose] public section

namespace OeisA397083

/-- All one-digit extensions of an $n$-digit number, in order of preference.
The exponent $j$ counts the digits to the right of the insertion. -/
def extensions (n x : ℕ) : List ℕ :=
  (List.range (n + 1)).reverse.flatMap fun j ↦
    ((List.range 10).filter fun d ↦ j != n || d != 0).map fun d ↦
      (10 * (x / 10 ^ j) + d) * 10 ^ j + x % 10 ^ j

/-- The $n$-th prime in the construction, absent at index zero and after termination. -/
def a : ℕ → Option ℕ
  | 0 => none
  | 1 => some 2
  | n + 2 => (a (n + 1)).bind fun x ↦
    (extensions (n + 1) x).find? fun y ↦ decide y.Prime

@[category test, AMS 11]
theorem a_1 : a 1 = some 2 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = some 23 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = some 223 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = some 1223 := by decide +kernel

/--
"Is the sequence infinite?"
-/
@[category research open, question, AMS 11]
theorem infinite_sequence : ∀ n ≥ 1, (a n).isSome := by
  sorry

end OeisA397083
