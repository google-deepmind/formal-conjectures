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
# Superstable configurations in Conway's Game of Life

In [MathOverflow question 132687](https://mathoverflow.net/questions/132687#question),
Joel David Hamkins asks (Question 1) whether there exists a superstable pattern in Conway's Game
of Life: a finite pattern containing a live cell that must eventually return at the same
coordinates under every possible choice of the initial exterior. The post leaves the answer open;
here we formalize Question 1 as an open existence question. Exterior boards may have infinitely
many live cells.

In an answer on the same thread, Noam D. Elkies discusses the related question of keeping a
particular cell alive at every tick regardless of the initial exterior.
-/

@[expose] public section

namespace Mathoverflow132687

/-- Coordinates of a cell on the square lattice. -/
abbrev Cell := ℤ × ℤ

/-- A board records the state of every cell, with `true` meaning alive. -/
abbrev Board := Cell → Bool

/-- The eight Moore-neighborhood offsets. -/
def offsets : Finset Cell :=
  {(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)}

/-- One synchronous B3/S23 update. At each cell only eight neighboring bits are read. -/
def step (b : Board) (p : Cell) : Bool :=
  let n := (offsets.filter fun d ↦ b (p - d)).card
  decide (n = 3 ∨ n = 2 ∧ b p = true)

/-- The board with precisely the members of `s` alive. -/
def boardOf (s : Finset Cell) : Board := fun p ↦ decide (p ∈ s)

/-- A finite step checks the union of the neighborhoods of the currently living cells. -/
def finiteStep (s : Finset Cell) : Finset Cell :=
  (s.biUnion fun q ↦ offsets.image (q + ·)).filter (fun p ↦ step (boardOf s) p)

/-- The finite calculation gives the same board at every lattice point. -/
@[category API, AMS 37 68]
theorem step_boardOf (s : Finset Cell) : step (boardOf s) = boardOf (finiteStep s) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  change step (boardOf s) p = true ↔ decide (p ∈ finiteStep s) = true
  rw [decide_eq_true_eq, finiteStep, Finset.mem_filter]
  refine ⟨fun h ↦ ⟨?_, h⟩, And.right⟩
  have hn := of_decide_eq_true h
  change (offsets.filter fun d ↦ boardOf s (p - d)).card = 3 ∨
    (offsets.filter fun d ↦ boardOf s (p - d)).card = 2 ∧ _ at hn
  have hpos : 0 < (offsets.filter fun d ↦ boardOf s (p - d)).card := by omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
  obtain ⟨hd, hs⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_biUnion.mpr ⟨p - d, of_decide_eq_true hs,
    Finset.mem_image.mpr ⟨d, hd, sub_add_cancel p d⟩⟩

/-- Finite evaluation remains exact at every generation. -/
@[category API, AMS 37 68]
theorem iterate_boardOf (t : ℕ) (s : Finset Cell) :
    step^[t] (boardOf s) = boardOf (finiteStep^[t] s) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_boardOf]

/-- The all-dead board is fixed. -/
@[category test, AMS 37 68]
theorem step_empty : step (boardOf ∅) = boardOf ∅ := by
  rw [step_boardOf]
  rfl

/-- The all-dead board stays empty for every number of generations. -/
@[category API, AMS 37 68]
theorem iterate_empty (t : ℕ) : step^[t] (boardOf ∅) = boardOf ∅ :=
  Function.IsFixedPt.iterate step_empty t

/-- Occurrence specifies both live and dead cells on a finite window. -/
def Matches (window live : Finset Cell) (b : Board) : Prop :=
  window.filter (fun p ↦ b p) = live

/-- A superstable pattern has a live cell and returns on the same window at a positive time
for every initial board which matches it. The return time may depend on the whole board.
The cells in `window \\ live` are prescribed dead. Starting from an arbitrary occurrence
at time zero suffices because the update is autonomous. -/
def IsSuperstable (window live : Finset Cell) : Prop :=
  live.Nonempty ∧ live ⊆ window ∧ ∀ b : Board, Matches window live b →
    ∃ t : ℕ, 0 < t ∧ Matches window live (step^[t] b)

/-- Does there exist a finite superstable pattern containing a live cell (Question 1), i.e., a
pattern on a finite window that must eventually return at the same coordinates under every
possible choice of the initial exterior? -/
@[category research open, question, AMS 37 68]
theorem mathoverflow_132687 : ∃ window live : Finset Cell, IsSuperstable window live := by
  sorry

/-- The two-by-two block on coordinates zero and one. -/
def block : Finset Cell := {(0, 0), (0, 1), (1, 0), (1, 1)}

/-- The isolated block is a still life. -/
@[category test, AMS 37 68]
theorem block_fixed : step (boardOf block) = boardOf block := by
  rw [step_boardOf]
  exact congrArg boardOf (by decide +kernel : finiteStep block = block)

/-- A horizontal row of three adjacent live cells. -/
def blinker : Finset Cell := {(-1, 0), (0, 0), (1, 0)}

/-- The isolated blinker has least positive period two. -/
@[category test, AMS 37 68]
theorem blinker_period_two :
    step^[2] (boardOf blinker) = boardOf blinker ∧ step (boardOf blinker) ≠ boardOf blinker := by
  constructor
  · rw [iterate_boardOf]
    let vertical : Finset Cell := {(0, -1), (0, 0), (0, 1)}
    have h₁ : finiteStep blinker = vertical := by decide +kernel
    have h₂ : finiteStep vertical = blinker := by decide +kernel
    change boardOf (finiteStep (finiteStep blinker)) = _
    rw [h₁, h₂]
  · intro h
    have hx := congrFun h (-1, 0)
    exact (by decide +kernel : step (boardOf blinker) (-1, 0) ≠ boardOf blinker (-1, 0)) hx

/-- The block with one extra exterior cell at `(2, 0)`. -/
def disturbed : Finset Cell := insert (2, 0) block

/-- The first generation of the disturbed block. -/
def generationOne : Finset Cell := {(0, 0), (0, 1), (1, -1), (2, 0), (2, 1)}
/-- The second generation of the disturbed block. -/
def generationTwo : Finset Cell := {(0, 0), (1, -1), (2, 0)}
/-- The last nonempty generation of the disturbed block. -/
def generationThree : Finset Cell := {(1, -1), (1, 0)}

/-- The four successive finite transitions of the hostile extension. -/
@[category test, AMS 37 68]
theorem disturbed_transitions :
    finiteStep disturbed = generationOne ∧ finiteStep generationOne = generationTwo ∧
    finiteStep generationTwo = generationThree ∧ finiteStep generationThree = ∅ := by
  decide +kernel

/-- The disturbed board has two live cells after three steps. -/
@[category test, AMS 37 68]
theorem disturbed_three : step^[3] (boardOf disturbed) = boardOf {(1, -1), (1, 0)} := by
  rw [iterate_boardOf]
  change boardOf (finiteStep (finiteStep (finiteStep disturbed))) = boardOf generationThree
  rw [disturbed_transitions.1, disturbed_transitions.2.1, disturbed_transitions.2.2.1]

/-- From generation four onwards the entire disturbed board is empty. -/
@[category test, AMS 37 68]
theorem disturbed_extinct (n : ℕ) : step^[n + 4] (boardOf disturbed) = boardOf ∅ := by
  rw [Function.iterate_add_apply, Function.iterate_succ_apply' step 3, disturbed_three]
  change step^[n] (step (boardOf generationThree)) = _
  rw [step_boardOf, disturbed_transitions.2.2.2, iterate_empty]

/-- At all positive times the hostile extension fails to reproduce the block in its window. -/
@[category test, AMS 37 68]
theorem disturbed_no_return (t : ℕ) (ht : 0 < t) :
    ¬ Matches block block (step^[t] (boardOf disturbed)) := by
  match t with
  | 0 => omega
  | 1 =>
    change ¬ Matches block block (step (boardOf disturbed))
    rw [step_boardOf, disturbed_transitions.1]
    unfold Matches
    decide +kernel
  | 2 =>
    change ¬ Matches block block (step (step (boardOf disturbed)))
    rw [step_boardOf, disturbed_transitions.1, step_boardOf, disturbed_transitions.2.1]
    unfold Matches
    decide +kernel
  | 3 =>
    rw [disturbed_three]
    unfold Matches
    decide +kernel
  | n + 4 =>
    rw [disturbed_extinct]
    unfold Matches
    decide +kernel

/-- Although an isolated block is fixed, the block window is not superstable. -/
@[category test, AMS 37 68]
theorem block_not_superstable : ¬ IsSuperstable block block := by
  rintro ⟨_, _, h⟩
  have hstart : Matches block block (boardOf disturbed) := by unfold Matches; decide +kernel
  obtain ⟨t, ht, hmatch⟩ := h (boardOf disturbed) hstart
  exact disturbed_no_return t ht hmatch

/-- No superstable window is contained in a translate of the $5 \times 5$ square: the smallest
axis-aligned rectangle containing a superstable window has width or height at least six.
This is a partial result on Question 1, which remains open.

A Lean 4 proof is in the public repository
[seryn33/palomar-life-box55](https://github.com/seryn33/palomar-life-box55) at commit
`e45fc66` (theorem `Mathoverflow132687.no_superstable_in_box55`). Its registration on
Palomar was requested on 30 December 2026 and is pending; the Palomar link will be added
through the `formal_proof` attribute once the entry is published.

The work was assisted by AI models. -/
@[category research solved, AMS 37 68]
theorem mathoverflow_132687.variants.no_superstable_in_box55 (v : Cell) (W L : Finset Cell)
    (hW : W ⊆ ((Finset.Icc (0 : ℤ) 4) ×ˢ (Finset.Icc (0 : ℤ) 4)).image (· + v)) :
    ¬ IsSuperstable W L := by
  sorry

end Mathoverflow132687
