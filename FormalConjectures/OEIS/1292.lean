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
# OEIS A001292

Concatenations of cyclic permutations of initial positive integers.
Kenichiro Kashihara conjectured that there are no perfect powers (other than 1)
in this sequence.

*References:*
- [OEIS A001292](https://oeis.org/A001292)
-/

@[expose] public section

namespace OeisA001292

/-- Concatenates a list of natural numbers represented in base 10. -/
def concatDigits (ns : List Nat) : Nat :=
  ns.foldl (fun acc n => acc * (10 ^ (Nat.log 10 n + 1)) + n) 0

/-- Predicate for numbers in the sequence of concatenations of cyclic permutations. -/
def IsCyclicConcatTerm (t : Nat) : Prop :=
  ∃ m : Nat, 1 ≤ m ∧ ∃ r : Nat, r < m ∧
    let l := List.range' (r + 1) (m - r) ++ List.range' 1 r
    t = concatDigits l

/-- Kashihara's conjecture: no perfect power (greater than 1) exists in the sequence. -/
@[category research open, AMS 11]
theorem kashihara_no_perfect_power :
    ∀ t : Nat, 1 < t → IsCyclicConcatTerm t → ¬ Nat.IsPerfectPower t := by
  sorry

end OeisA001292
