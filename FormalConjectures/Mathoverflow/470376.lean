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
# Single-stone edge templates in Hex on every row

*References:*
- [mathoverflow/470376](https://mathoverflow.net/questions/470376), question 3,
  asked by user [*hzy*](https://mathoverflow.net/users/527311/hzy)
- [HexWiki: Open problems about edge templates](https://www.hexwiki.net/index.php/Open_problems_about_edge_templates)

A template guarantees that a stone is connected to the edge even when the opponent moves first
inside the template's carrier. Single-stone edge templates are known up to the 7th row; no 8th row
template was known when the question was asked.

Conventions:
* Cells are `(row, col) : ℤ × ℤ` in axial coordinates on the half-board `row ≥ 1`; row $1$
  touches Black's edge. The neighbours of `(r, c)` are `(r, c ± 1)`, `(r ± 1, c)`,
  `(r + 1, c - 1)` and `(r - 1, c + 1)`.
* The black stone is at `(N, 0)`. It is connected to the edge when a chain of adjacent black
  cells joins it to a cell of row $1$.
* The carrier is a duplicate-free list of empty cells in rows `≥ 1`. White moves first, and the
  players alternate, each claiming an empty carrier cell. A White move outside the carrier only
  gives Black a free move, so this finite game is the template condition. Carriers are finite, so
  a minimal one exists as soon as some carrier works.
-/

@[expose] public section

namespace Mathoverflow470376

/-- A cell `(row, col)` of the Hex board, in axial coordinates. -/
abbrev Cell := ℤ × ℤ

/-- Hex adjacency in axial coordinates. -/
def adj (a b : Cell) : Bool :=
  (b.1 - a.1, b.2 - a.2) ∈ ([(0, 1), (0, -1), (1, 0), (-1, 0), (1, -1), (-1, 1)] : List (ℤ × ℤ))

/-- One growth step of the black chain `reached` inside the black cells `black`. -/
def grow (black reached : List Cell) : List Cell :=
  reached ++ black.filter (fun x => !reached.contains x && reached.any (adj x))

/-- The stone `s` is joined to row $1$ through the cells `black`. -/
def connected (black : List Cell) (s : Cell) : Bool :=
  ((grow black)^[black.length + 1] [s]).any (fun x => x.1 = 1)

/-- Black, owning the cells `black` and the stone `s`, wins the game on the empty cells `empty`
(White moves next iff `whiteToMove`). Black wins when the stone is connected to the edge. -/
def blackWins (s : Cell) : ℕ → List Cell → List Cell → Bool → Bool
  | 0, _, black, _ => connected black s
  | n + 1, empty, black, whiteToMove =>
    if connected black s then true
    else if empty = [] then false
    else if whiteToMove then empty.all (fun c => blackWins s n (empty.erase c) black false)
    else empty.any (fun c => blackWins s n (empty.erase c) (c :: black) true)

/-- `S` is the carrier of an edge template for a single black stone on row `N`. -/
def IsEdgeTemplate (N : ℕ) (S : List Cell) : Prop :=
  S.Nodup ∧ (∀ c ∈ S, 1 ≤ c.1) ∧ ((N : ℤ), 0) ∉ S ∧
    blackWins ((N : ℤ), 0) S.length S [] true = true

/-- A stone on row $1$ is already connected: the empty carrier works. -/
@[category test, AMS 5 91]
theorem isEdgeTemplate_one : IsEdgeTemplate 1 [] := by
  refine ⟨List.nodup_nil, by simp, by simp, by decide⟩

/-- On row $2$ the two cells below the stone form a template (the bridge to the edge). -/
@[category test, AMS 5 91]
theorem isEdgeTemplate_two : IsEdgeTemplate 2 [(1, 0), (1, 1)] := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- On row $2$ a single cell below the stone is not a template. -/
@[category test, AMS 5 91]
theorem not_isEdgeTemplate_two_single : ¬ IsEdgeTemplate 2 [(1, 0)] := by
  rintro ⟨-, -, -, h⟩
  revert h
  decide

/--
For arbitrarily large $N$, does an $N$-th row edge template exist? That is: for every $N \ge 1$,
is there a finite carrier in which a single black stone on row $N$ stays connected to the edge
even when White moves first?
-/
@[category research open, question, AMS 5 91]
theorem exists_edgeTemplate : ∀ N : ℕ, 1 ≤ N → ∃ S : List Cell, IsEdgeTemplate N S := by
  sorry

end Mathoverflow470376
