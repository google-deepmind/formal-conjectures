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

*References:*
- [Be08] József Beck, *Combinatorial Games: Tic-Tac-Toe Theory*, Encyclopedia of Mathematics
  and its Applications 114, Cambridge University Press, 2008, Open Problem 4.1, p. 60.
- [mathoverflow/471302](https://mathoverflow.net/questions/471302) poses the same question
  from an arbitrary finite opening.
-/

@[expose] public section

namespace CombinatorialGamesTicTacToeTheory

/-- A position on the infinite board: the points held by Black and the points held by White.
A legal move takes an unoccupied point, so the two sets of a reachable position are
disjoint. -/
abbrev Position := Finset (ℤ × ℤ) × Finset (ℤ × ℤ)

/-- The four directions of a line on $\mathbb{Z}^2$, one for each pair of opposite
directions. The zero vector is not among them, so a single stone is never a run. -/
def directions : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (1, 1), (1, -1)}

/-- `S` holds `k` consecutive points on a line: there is a starting point `p` and a direction
`d` with `p + i • d ∈ S` for every `i < k`. -/
def HasRun (S : Finset (ℤ × ℤ)) (k : ℕ) : Prop :=
  ∃ p : ℤ × ℤ, ∃ d ∈ directions, ∀ i < k, (p.1 + i * d.1, p.2 + i * d.2) ∈ S

/-- Black, to move, can force a win. Either some legal move completes five for Black, or some
legal move leaves White unable to complete five and a forced win for Black after every legal
reply. A White five ends the game, so `hsafe` is what makes this "Black wins" rather than
"Black eventually makes five". -/
inductive BlackWins : Position → Prop
  | now (P : Position) (b : ℤ × ℤ) (hb : b ∉ P.1) (hb' : b ∉ P.2)
      (h : HasRun (insert b P.1) 5) : BlackWins P
  | later (P : Position) (b : ℤ × ℤ) (hb : b ∉ P.1) (hb' : b ∉ P.2)
      (hsafe : ∀ w : ℤ × ℤ, w ∉ insert b P.1 → w ∉ P.2 → ¬ HasRun (insert w P.2) 5)
      (h : ∀ w : ℤ × ℤ, w ∉ insert b P.1 → w ∉ P.2 →
        BlackWins (insert b P.1, insert w P.2)) :
      BlackWins P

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

/-- **Beck's Open Problem 4.1** [Be08]: is unrestricted five-in-a-row a first player win?
Black moves first on the empty board. -/
@[category research open, question, AMS 5 91]
theorem open_problem_4_1 : BlackWins (∅, ∅) := by
  sorry

end CombinatorialGamesTicTacToeTheory
