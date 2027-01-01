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
# The Snake and the Hunter

*Reference:* [mathoverflow/244949](https://mathoverflow.net/questions/244949)
asked by user [*Bernardo Recamán Santos*](https://mathoverflow.net/users/60732/bernardo-recam%c3%a1n-santos)

The game is played on a rectangular grid of points, say $6 \times 6$. The snake moves first and
joins two adjacent points (horizontally or vertically adjacent, not diagonally) by a line. From
then on the players alternate (hunter, snake, hunter, …), each lengthening the snake by one line
at either of its two ends, without the snake "biting" itself, i.e. without revisiting a point.
The round ends when neither end can be extended; its result is the number of lines of the snake.
The snake tries to make it as long as possible, the hunter as short as possible.

A snake is encoded as the list of its points in order; its length is the list length minus one.
`value k s snakeToMove` is the optimal final length from the snake `s`, where `k` bounds the
number of moves still possible (the recursion is structural in `k`).
-/

@[expose] public section

namespace Mathoverflow244949

/-- Two grid points are joined by a line: horizontally or vertically adjacent. -/
def Adj {R C : ℕ} (p q : Fin R × Fin C) : Bool :=
  (p.1 = q.1 && (p.2.val + 1 = q.2.val || q.2.val + 1 = p.2.val)) ||
  (p.2 = q.2 && (p.1.val + 1 = q.1.val || q.1.val + 1 = p.1.val))

/-- The grid points, row by row. -/
def points (R C : ℕ) : List (Fin R × Fin C) :=
  (List.finRange R).flatMap fun i => (List.finRange C).map fun j => (i, j)

/-- All snakes obtained from `s` by one legal lengthening at either end. -/
def extensions {R C : ℕ} (s : List (Fin R × Fin C)) : List (List (Fin R × Fin C)) :=
  match s.head?, s.getLast? with
  | some h, some t =>
      ((points R C).filter (fun v => Adj h v && !(s.contains v))).map
          (fun v => v :: s) ++
      ((points R C).filter (fun v => Adj t v && !(s.contains v))).map
          (fun v => s ++ [v])
  | _, _ => []

/-- Optimal final length (number of lines) from the snake `s`; `snakeToMove` says whose turn it
is. -/
def value {R C : ℕ} : ℕ → List (Fin R × Fin C) → Bool → ℕ
  | 0, s, _ => s.length - 1
  | k + 1, s, snakeToMove =>
      match extensions s with
      | [] => s.length - 1
      | e :: es =>
          if snakeToMove then
            es.foldl (fun acc s' => max acc (value k s' false)) (value k e false)
          else
            es.foldl (fun acc s' => min acc (value k s' true)) (value k e true)

/-- The value of a round on the $R \times C$ grid: the snake picks the opening line, then the
hunter moves. -/
def gameValue (R C : ℕ) : ℕ :=
  (((points R C).flatMap fun p => (points R C).map fun q => (p, q)).filter
      (fun e => Adj e.1 e.2)).foldl
    (fun acc e => max acc (value (R * C) [e.1, e.2] false)) 0

/-- On the $2 \times 2$ grid the snake always visits all four points. -/
@[category test, AMS 91]
theorem gameValue_two_two : gameValue 2 2 = 3 := by
  decide +kernel

/-- On the $2 \times 3$ grid the snake can force a Hamiltonian path. -/
@[category test, AMS 91]
theorem gameValue_two_three : gameValue 2 3 = 5 := by
  decide +kernel

def snake_and_hunter.answer : ℕ := sorry

/--
If both players play optimally during a round on the $6 \times 6$ grid, what is the length of the
snake obtained?
-/
@[category research open, question value, AMS 5 91]
theorem snake_and_hunter : gameValue 6 6 = snake_and_hunter.answer := by
  sorry

end Mathoverflow244949
