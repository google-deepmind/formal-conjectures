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
# Column-Row Impartial Merge

Column-Row Impartial Merge (CRIM) is an impartial game played on integer partitions. A move removes
one row or one column from the Young diagram of the current partition, and the remaining parts
reattach to form a single partition. The player who cannot move, because the partition is empty,
loses. A partition is a `P`-position if the player to move loses.

The Dyson rank of a partition with `r` rows and largest part `λ₁` is `|r - λ₁|`. The paper proves
that every `P`-position in several families has even rank, and conjectures that this holds for all
`P`-positions. A computer search over all partitions of size at most `45` finds no exception.

*Reference:* [arxiv/2606.16828](https://arxiv.org/abs/2606.16828)
**CRIM: A Natural Game on Integer Partitions**
-/

@[expose] public section

namespace Arxiv.«2606.16828»

/-- A partition is a multiset of positive integers, the lengths of the rows of its Young diagram. -/
abbrev Position := Multiset ℕ

/-- Remove the column with index `j` (counted from `1`): every part of length at least `j` loses one
cell, and parts that become empty disappear. -/
def removeColumn (j : ℕ) (m : Position) : Position :=
  (m.map fun a => if j ≤ a then a - 1 else a).filter (0 < ·)

/-- The positions reachable in one move: remove a row, or remove a column that exists. -/
def moves (m : Position) : Set Position :=
  {n | (∃ a ∈ m, n = m.erase a) ∨ ∃ j, 1 ≤ j ∧ j ≤ m.sup ∧ n = removeColumn j m}

mutual

/-- A `P`-position: the player to move loses, so every move leads to an `N`-position. -/
inductive IsPPosition : Position → Prop
  | intro (m : Position) (h : ∀ n ∈ moves m, IsNPosition n) : IsPPosition m

/-- An `N`-position: the player to move wins, so some move leads to a `P`-position. -/
inductive IsNPosition : Position → Prop
  | intro (m n : Position) (hn : n ∈ moves m) (h : IsPPosition n) : IsNPosition m

end

/-- The Dyson rank of a partition: the absolute difference between the number of rows and the
largest part. -/
def rank (m : Position) : ℕ := ((m.card : ℤ) - m.sup).natAbs

/--
**Conjecture 1** of the paper: every `P`-position of CRIM has even rank.
-/
@[category research open, AMS 5 91]
theorem crim_p_position_even_rank (m : Position) (hm : ∀ a ∈ m, 0 < a)
    (h : IsPPosition m) : Even (rank m) := by
  sorry

end Arxiv.«2606.16828»
