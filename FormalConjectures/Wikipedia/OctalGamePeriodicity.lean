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
# Periodicity of finite octal games

An *octal game* $d_0.d_1 d_2 d_3 \dots$ is an impartial take-and-break heap game. A move selects
one heap and removes $k \ge 0$ tokens from it, and the octal digit $d_k$ says what may be left
behind: the bit $1$ of $d_k$ allows leaving no heap (only when the whole heap is removed), the bit
$2$ allows leaving one smaller heap, and the bit $4$ allows splitting the remainder into two
nonempty heaps. For $k = 0$, only bit $4$ (splitting a heap of size at least $2$ into two strictly
smaller nonempty heaps without removing tokens) is legal, so $d_0 \in \{0, 4\}$. The game is
*finite* when only finitely many digits $d_k$ are nonzero.

*References:*
- R. K. Guy, *Unsolved problems in combinatorial games*, in *Games of No Chance*,
  MSRI Publ. **29** (1996), 475–491 (Problem 2, p. 475).
  [PDF](https://library.slmath.org/books/Book29/files/unsolved.pdf)
- [Wikipedia: Octal game](https://en.wikipedia.org/wiki/Octal_game)
- [MathWorld: Octal Game](https://mathworld.wolfram.com/OctalGame.html)

Richard Guy asked whether the Sprague–Grundy sequence of every finite octal game is eventually
periodic. This is known for many individual games, such as Kayles $0.77$ and Dawson's Chess
$0.137$, but remains open in general. (The MathWorld entry notes proposed counterexamples awaiting
independent review; the problem is retained as open pending verification.)
-/

@[expose] public section

namespace OctalGamePeriodicity

/-- The least nonnegative integer absent from the list. -/
def mex (values : List ℕ) : ℕ :=
  (List.range (values.length + 1)).findIdx fun k => !(values.contains k)

/-- The options obtained by splitting a heap of `r` tokens into two nonempty heaps, using the
already computed Grundy values `g`. -/
def splitOptions (g : List ℕ) (r : ℕ) : List ℕ :=
  (List.range (r - 1)).map fun i => g.getD (i + 1) 0 ^^^ g.getD (r - 1 - i) 0

/-- The Grundy values reachable in one move from a heap of `n` tokens in the octal game
$d_0.d_1 d_2 \dots$ where `d0` is the zero-removal digit (with bit $4$ allowing a split of a
heap of size $\ge 2$ into two nonempty heaps without removing tokens) and `code` is the list of
positive-removal digits $d_1, d_2, \dots$, using the already computed Grundy values `g`. -/
def options (d0 : ℕ) (code : List ℕ) (g : List ℕ) (n : ℕ) : List ℕ :=
  (if 2 ≤ n ∧ (d0 / 4) % 2 = 1 then splitOptions g n else []) ++
  (List.range n).flatMap fun j =>
    let k := j + 1
    let d := code.getD j 0
    let r := n - k
    (if r = 0 ∧ d % 2 = 1 then [0] else []) ++
    (if 1 ≤ r ∧ (d / 2) % 2 = 1 then [g.getD r 0] else []) ++
    (if 2 ≤ r ∧ (d / 4) % 2 = 1 then splitOptions g r else [])

/-- The Grundy values `G(0), G(1), ..., G(n)` of the octal game `d0.code`. -/
def grundyTable (d0 : ℕ) (code : List ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
      let g := grundyTable d0 code n
      g ++ [mex (options d0 code g (n + 1))]

/-- The Sprague–Grundy value `G(n)` of a heap of `n` tokens in the octal game `d0.code`. -/
def grundy (d0 : ℕ) (code : List ℕ) (n : ℕ) : ℕ :=
  (grundyTable d0 code n).getD n 0

/-- A sequence is *eventually periodic* if it is periodic from some point on. -/
def EventuallyPeriodic (G : ℕ → ℕ) : Prop :=
  ∃ p N : ℕ, 0 < p ∧ ∀ n, N ≤ n → G (n + p) = G n

/--
**Guy's periodicity problem for finite octal games.** The Sprague–Grundy sequence of every finite
octal game $d_0.d_1 d_2 \dots$ (with $d_0 \in \{0, 4\}$ and octal digits $d_k \le 7$) is eventually
periodic.
-/
@[category research open, question, AMS 5 91]
theorem finite_octal_game_eventually_periodic :
    ∀ (d0 : ℕ) (code : List ℕ), (d0 = 0 ∨ d0 = 4) → (∀ d ∈ code, d ≤ 7) →
      EventuallyPeriodic (grundy d0 code) := by
  sorry

/-- The subtraction game $0.3$: one token may be removed from a heap, leaving zero or one heap.
Its first Grundy values are $0, 1, 0, 1$. -/
@[category test, AMS 5 91]
theorem grundy_subtraction_one :
    (List.range 4).map (grundy 0 [3]) = [0, 1, 0, 1] := by decide +kernel

/-- Dawson's Chess $0.137$: its first Grundy values are $0, 1, 1, 2, 0, 3, 1, 1, 0, 3$. -/
@[category test, AMS 5 91]
theorem grundy_dawsons_chess :
    (List.range 10).map (grundy 0 [1, 3, 7]) = [0, 1, 1, 2, 0, 3, 1, 1, 0, 3] := by decide +kernel

/-- Dawson's Kayles $0.07$: its first Grundy values are $0, 0, 1, 1, 2, 0, 3, 1, 1, 0, 3$. -/
@[category test, AMS 5 91]
theorem grundy_dawsons_kayles :
    (List.range 11).map (grundy 0 [0, 7]) = [0, 0, 1, 1, 2, 0, 3, 1, 1, 0, 3] := by decide +kernel

/-- Kayles $0.77$: its first Grundy values are $0, 1, 2, 3, 1, 4, 3, 2, 1, 4, 2, 6$. -/
@[category test, AMS 5 91]
theorem grundy_kayles :
    (List.range 12).map (grundy 0 [7, 7]) = [0, 1, 2, 3, 1, 4, 3, 2, 1, 4, 2, 6] := by decide +kernel

/-- The pure splitting game $4.0$: any heap of size $\ge 2$ may be split into two nonempty heaps.
Its first Grundy values are $0, 0, 1, 0, 1, 0$. -/
@[category test, AMS 5 91]
theorem grundy_pure_split :
    (List.range 6).map (grundy 4 []) = [0, 0, 1, 0, 1, 0] := by decide +kernel

end OctalGamePeriodicity
