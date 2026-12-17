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
# Losing pile sizes in the octal game .404

A move removes one or three stones from a pile and splits the remainder into two
nonempty piles. The player who cannot move loses. The sequence lists the starting
pile sizes $n$ with Sprague–Grundy value $G(n)=0$, including the empty position.

*References:*
- [A394752](https://oeis.org/A394752)
- [Table of losing pile sizes](https://oeis.org/A394752/b394752.txt)
-/

@[expose] public section

namespace OeisA394752

/-- The least nonnegative integer absent from the list. If every smaller candidate
occurs, the length of the list itself must be missing. -/
def mex (values : List ℕ) : ℕ :=
  (List.range values.length).findIdx fun k => !(values.contains k)

/-- For a remainder $r$, pair $G(1),\ldots,G(r-1)$ with the reverse list.
The first $\lfloor r/2\rfloor$ pairs give each unordered split once. -/
def splitValues (earlier : List ℕ) (r : ℕ) : List ℕ :=
  let parts := earlier.tail.take (r - 1)
  List.zipWith (· ^^^ ·) (parts.take (r / 2)) parts.reverse

/-- The first $n$ values, starting with $G(0)$. Each step takes the minimum
excluded value over both legal removals. Remainders below two give no splits. -/
def grundyTable : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
      let earlier := grundyTable n
      earlier ++ [mex (splitValues earlier (n - 1) ++ splitValues earlier (n - 3))]

@[category API, AMS 5 91]
theorem grundy_table_length (n : ℕ) : (grundyTable n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [grundyTable, ih]

/-- Every positive split with the smaller pile listed first contributes one entry. -/
@[category API, AMS 5 91]
theorem split_values_length {n r : ℕ} (h : r ≤ n) :
    (splitValues (grundyTable n) r).length = r / 2 := by
  simp only [splitValues, List.length_zipWith, List.length_take, List.length_reverse,
    List.length_tail, grundy_table_length]
  omega

/-- The Sprague–Grundy value of a single pile of $n$ stones. -/
def grundy (n : ℕ) : ℕ :=
  (grundyTable (n + 1))[n]'(by simp [grundy_table_length])

/-- The player to move loses from a pile of $n$ stones under optimal play. -/
def A (n : ℕ) : Prop := grundy n = 0

instance (n : ℕ) : Decidable (A n) := inferInstanceAs (Decidable (grundy n = 0))

@[category test, AMS 5 91]
theorem a_0 : A 0 := by decide

@[category test, AMS 5 91]
theorem a_1 : A 1 := by decide

@[category test, AMS 5 91]
theorem a_2 : A 2 := by decide

@[category test, AMS 5 91]
theorem a_20 : A 20 := by decide +kernel

@[category test, AMS 5 91]
theorem a_28 : A 28 := by decide +kernel

/-- Taking one stone leaves the first legal split, $1+1$. -/
@[category test, AMS 5 91]
theorem a_3 : ¬ A 3 := by decide

@[category test, AMS 5 91]
theorem a_6 : ¬ A 6 := by decide +kernel

/-- At $6$ stones the two splits after taking one give the same value.
Taking three contributes the missing option $0$. -/
@[category test, AMS 5 91]
theorem options_six :
    splitValues (grundyTable 6) 5 = [1, 1] ∧
    splitValues (grundyTable 6) 3 = [0] ∧ grundy 6 = 2 := by decide +kernel

/--
"Conjecture: a(7) = 286 is the largest P-position; equivalently, every n >= 287 is an
N-position (first player wins)."
– [A394752](https://oeis.org/A394752)
-/
@[category research open, AMS 5 91]
theorem largest_losing_pile : IsGreatest {n : ℕ | A n} 286 := by
  sorry

end OeisA394752
