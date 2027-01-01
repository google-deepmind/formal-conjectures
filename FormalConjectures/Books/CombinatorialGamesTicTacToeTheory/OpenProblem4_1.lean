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
# Unrestricted five-in-a-row

Beck's Open Problem 4.1 asks whether unrestricted five-in-a-row on the infinite board
$\mathbb{Z}^2$ is a first player win.

Black moves first on the empty board. The players alternate placing one stone on an
unoccupied point, there are no forbidden moves, and the first player to hold five consecutive
stones horizontally, vertically or diagonally wins.

Beck's question is about the empty board and names the winner: it asks whether the *first*
player wins. Conjecture 1 of [mathoverflow/471302] is broader in two ways. It starts from an
arbitrary legal nonterminal opening rather than the empty board, and it asserts only that
*one* of the two players has a winning strategy, so the winner need not be Black. It is a
no-draw statement, and it remains open.

*References:*
- [Be08] József Beck, *Combinatorial Games: Tic-Tac-Toe Theory*, Encyclopedia of Mathematics
  and its Applications 114, Cambridge University Press, 2008, Open Problem 4.1, p. 60.
- [mathoverflow/471302](https://mathoverflow.net/questions/471302), Conjecture 1: from a
  finite opening one of the players has a winning strategy.
- [IGL] The `Gomoku.blackWins` result of
  [xingmengqaq/infinite-gomoku-lean](https://github.com/xingmengqaq/infinite-gomoku-lean/blob/8f1d07bffca4e459ff1206c8a9101833c1453a67/lean/Gomoku.lean#L12-L18),
  a Lean development of the same rules which reports a first player win on the empty board.
-/

@[expose] public section

namespace CombinatorialGamesTicTacToeTheory

/-- A position on the infinite board: the points held by the player to move, then the points
held by the other player. Carrying the player to move in the first component is what records
whose turn it is, so a position says who plays next as well as where the stones are. A legal
move takes an unoccupied point, so the two sets of a reachable position are disjoint. -/
abbrev Position := Finset (ℤ × ℤ) × Finset (ℤ × ℤ)

/-- The four directions of a line on $\mathbb{Z}^2$, one for each pair of opposite
directions. The zero vector is not among them, so a single stone is never a run. -/
def directions : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (1, 1), (1, -1)}

/-- `S` holds `k` consecutive points on a line: there is a starting point `p` and a direction
`d` with `p + i • d ∈ S` for every `i < k`. -/
def HasRun (S : Finset (ℤ × ℤ)) (k : ℕ) : Prop :=
  ∃ p : ℤ × ℤ, ∃ d ∈ directions, ∀ i < k, (p.1 + i * d.1, p.2 + i * d.2) ∈ S

/-- The player to move can force a win. Either some legal move completes five for them, or
some legal move leaves the other player unable to complete five and a forced win after every
legal reply. A five for the other player ends the game, so `hsafe` is what makes this "wins"
rather than "eventually makes five". -/
inductive MoverWins : Position → Prop
  | now (P : Position) (b : ℤ × ℤ) (hb : b ∉ P.1) (hb' : b ∉ P.2)
      (h : HasRun (insert b P.1) 5) : MoverWins P
  | later (P : Position) (b : ℤ × ℤ) (hb : b ∉ P.1) (hb' : b ∉ P.2)
      (hsafe : ∀ w : ℤ × ℤ, w ∉ insert b P.1 → w ∉ P.2 → ¬ HasRun (insert w P.2) 5)
      (h : ∀ w : ℤ × ℤ, w ∉ insert b P.1 → w ∉ P.2 →
        MoverWins (insert b P.1, insert w P.2)) :
      MoverWins P

/-- A run of length zero is trivial, for every set. The statement below only uses
`HasRun _ 5`. -/
@[category test, AMS 5 91]
theorem hasRun_zero (S : Finset (ℤ × ℤ)) : HasRun S 0 :=
  ⟨(0, 0), (1, 0), by decide, by omega⟩

/-- A run of `k` points gives a run of every shorter length. -/
@[category test, AMS 5 91]
theorem HasRun.mono {S : Finset (ℤ × ℤ)} {j k : ℕ} (h : HasRun S k) (hjk : j ≤ k) :
    HasRun S j := by
  obtain ⟨p, d, hd, h⟩ := h
  exact ⟨p, d, hd, fun i hi => h i (hi.trans_le hjk)⟩

/-- Five consecutive points on the first axis form a run. -/
@[category test, AMS 5 91]
theorem hasRun_five_row :
    HasRun {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)} 5 :=
  ⟨(0, 0), (1, 0), by decide, by decide⟩

/-- Five consecutive points on a diagonal form a run. -/
@[category test, AMS 5 91]
theorem hasRun_five_diagonal :
    HasRun {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)} 5 :=
  ⟨(0, 0), (1, 1), by decide, by decide⟩

/-- The player to move loses: every legal move fails to complete five for them and hands the
other player a forced win. This is the other player having a winning strategy, which is not
the same as the player to move lacking one, since a priori the game could be a draw. -/
def MoverLoses (P : Position) : Prop :=
  ∀ x : ℤ × ℤ, x ∉ P.1 → x ∉ P.2 →
    ¬ HasRun (insert x P.1) 5 ∧ MoverWins (P.2, insert x P.1)

/-- A legal nonterminal opening: no point carries two stones, and neither player already holds
five, so the game is still running and it is the first component's turn. -/
def IsLegalOpening (P : Position) : Prop :=
  Disjoint P.1 P.2 ∧ ¬ HasRun P.1 5 ∧ ¬ HasRun P.2 5

/-- The empty board is a legal nonterminal opening, so
`mathoverflow_471302_conjecture_1` below applies at `P = (∅, ∅)` and gives
`MoverWins (∅, ∅) ∨ MoverLoses (∅, ∅)`. Beck's Open Problem 4.1 asks for the left
disjunct, so it is the stronger statement at this position. -/
@[category test, AMS 5 91]
theorem isLegalOpening_empty : IsLegalOpening (∅, ∅) := by
  have h5 : ¬ HasRun (∅ : Finset (ℤ × ℤ)) 5 := by
    rintro ⟨p, d, -, h⟩
    simpa using h 0 (by norm_num)
  exact ⟨Finset.disjoint_empty_left _, h5, h5⟩

/-- **Conjecture 1 of [mathoverflow/471302]**: from a finite opening one of the players has a
winning strategy. The winner need not be the player to move, and the opening need not be the
empty board, so it covers more openings than Beck's Open Problem 4.1 below while leaving
open which player wins. It rules out a draw from every legal nonterminal opening. -/
@[category research open, AMS 5 91]
theorem mathoverflow_471302_conjecture_1 (P : Position) (hP : IsLegalOpening P) :
    MoverWins P ∨ MoverLoses P := by
  sorry

/-- **Beck's Open Problem 4.1** [Be08]: is unrestricted five-in-a-row a first player win?
Black moves first on the empty board, so this asks for a win for the player to move from the
empty position. [IGL] is a Lean development of the same rules that reports a first player
win, but it is unrefereed and the 240 native Boolean certificate checks its README reports
have not been replayed here, so the problem is recorded as open. -/
@[category research open, question, AMS 5 91]
theorem open_problem_4_1 : MoverWins (∅, ∅) := by
  sorry

end CombinatorialGamesTicTacToeTheory
