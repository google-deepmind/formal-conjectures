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
# Maximum number of rooks with a path to the edge

On an $n \times n$ board, each rook must be able to reach an edge while all other rooks
stay in place. The rook may turn and may only enter empty squares. A rook on an edge
can leave immediately. The maximum number of rooks is $a(n)$.

*References:*
- [A335445](https://oeis.org/A335445)
- Andrew Howroyd, [Construction giving a lower bound](https://oeis.org/A335445/a335445.txt).
-/

@[expose] public section

namespace OeisA335445

abbrev Cell (n : ℕ) := Fin n × Fin n

variable {n : ℕ}

/-- A square on any of the four edges. -/
def onEdge (p : Cell n) : Bool :=
  p.1.val == 0 || p.2.val == 0 || p.1.val + 1 == n || p.2.val + 1 == n

/-- A single horizontal or vertical step. -/
def adjacent (p q : Cell n) : Bool :=
  Nat.dist p.1.val q.1.val + Nat.dist p.2.val q.2.val == 1

/-- Can the rook reach an edge in at most the given number of steps through empty squares? -/
def canExit (holes : Finset (Cell n)) : ℕ → Cell n → Bool
  | 0, p => onEdge p
  | k + 1, p => onEdge p || decide (∃ q ∈ holes, adjacent p q ∧ canExit holes k q)

/-- Only interior rooks need a path. A shortest path visits each empty square at most once. -/
def valid (holes : Finset (Cell n)) : Bool :=
  let interior := (Finset.univ : Finset (Cell n)).filter fun p => !onEdge p
  decide (∀ p ∈ interior, p ∈ holes ∨ canExit holes holes.card p)

/-- All valid placements with exactly $k$ empty squares, represented by those squares. -/
def layouts (n k : ℕ) : Finset (Finset (Cell n)) :=
  ((Finset.univ : Finset (Cell n)).powersetCard k).filter fun s => valid s

@[category API, AMS 5]
theorem mem_layouts {k : ℕ} {s : Finset (Cell n)} :
    s ∈ layouts n k ↔ s.card = k ∧ valid s := by
  simp [layouts]

/-- The board without rooks is valid. -/
@[category API, AMS 5]
theorem exists_layout (n : ℕ) : ∃ k, (layouts n k).Nonempty :=
  ⟨_, Finset.univ, mem_layouts.mpr ⟨rfl, by simp [valid]⟩⟩

/-- Subtract the minimum number of empty squares from the board area. -/
def a (n : ℕ) : ℕ := n ^ 2 - Nat.find (exists_layout n)

/-- A valid board is optimal if every board with fewer empty squares fails. -/
@[category API, AMS 5]
theorem a_eq_of_min_holes (s : Finset (Cell n)) (hs : valid s)
    (h : ∀ k ∈ Finset.range s.card, layouts n k = ∅) : a n = n ^ 2 - s.card := by
  apply congrArg (n ^ 2 - ·)
  apply (Nat.find_eq_iff _).mpr
  refine ⟨⟨s, mem_layouts.mpr ⟨rfl, hs⟩⟩, fun k hk => ?_⟩
  rw [h k (Finset.mem_range.mpr hk)]
  exact Finset.not_nonempty_empty

@[category test, AMS 5]
theorem a_0 : a 0 = 0 := by simp [a]

@[category test, AMS 5]
theorem a_1 : a 1 = 1 :=
  a_eq_of_min_holes (n := 1) ∅ (by decide) (by decide)

@[category test, AMS 5]
theorem a_2 : a 2 = 4 :=
  a_eq_of_min_holes (n := 2) ∅ (by decide) (by decide)

@[category test, AMS 5]
theorem a_3 : a 3 = 8 :=
  a_eq_of_min_holes (n := 3) {(1, 1)} (by decide) (by decide)

set_option maxRecDepth 4096 in
@[category test, AMS 5]
theorem a_4 : a 4 = 13 :=
  a_eq_of_min_holes (n := 4) {(0, 1), (1, 1), (2, 1)}
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
@[category test, AMS 5]
theorem a_5 : a 5 = 21 :=
  a_eq_of_min_holes (n := 5) {(0, 2), (1, 2), (2, 2), (3, 2)}
    (by decide +kernel) (by decide +kernel)

/-- A single empty corner does not let the central rook out. -/
@[category test, AMS 5]
theorem corner_not_enough : valid (n := 3) {(0, 0)} = false := by decide

/-- An adjacent empty square is of no use if it is cut off from the edge. -/
@[category test, AMS 5]
theorem trapped_rook : canExit (n := 4) {(1, 1)} 1 (2, 1) = false := by decide

/-- The rook at $(2,2)$ must turn to leave through the gap at $(0,1)$. -/
@[category test, AMS 5]
theorem escape_with_turn :
    canExit (n := 4) {(0, 1), (1, 1), (2, 1)} 3 (2, 2) = true := by decide

/--
"a(3*k) >= 2*k*(3*k + 1); a(3*k+1) >= 6*k^2 + 6*k + 1; a(3*k+2) >= (2*k + 1)*(3*k + 4).
Conjecturally these inequalities hold with equality."
- Andrew Howroyd, Nov 29 2026, [A335445](https://oeis.org/A335445).

The three constructions are conjectured to be optimal for every positive board size.
-/
@[category research open, AMS 5]
theorem rook_escape :
    (∀ k : ℕ, 1 ≤ k → a (3 * k) = 2 * k * (3 * k + 1)) ∧
    (∀ k : ℕ, a (3 * k + 1) = 6 * k ^ 2 + 6 * k + 1) ∧
    (∀ k : ℕ, a (3 * k + 2) = (2 * k + 1) * (3 * k + 4)) := by
  sorry

end OeisA335445
