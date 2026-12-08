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
# KRvK positions with a given distance to mate on an $n \times n$ board

$A(n,k)$ ($n \ge 3$, $k \ge 0$) is the number of positions of the king and rook versus king
endgame on an $n \times n$ board with distance to mate (DTM) $k$, measured in ply, counted up to
the $8$ symmetries of the square. Positions that are stalemate, or in which the lone king can
capture the rook at once, are draws and are not counted. $A(n,0)$ counts checkmates.

Conventions: a position is legal when the three pieces are on distinct squares of the board, the
kings are not adjacent, and the lone king is not in check when the rook side is to move. The DTM
is the least $k$ such that the rook side can force checkmate within $k$ ply.

*References:*
- [A358339](https://oeis.org/A358339)
-/

@[expose] public section

namespace OeisA358339

/-- A KRvK position: the king `wk` and rook `wr` of the rook side, the lone king `bk`, and
whether the rook side is to move. -/
structure Pos where
  wk : ℤ × ℤ
  wr : ℤ × ℤ
  bk : ℤ × ℤ
  wtm : Bool

/-- The square `s` lies on the `n × n` board. -/
def OnBoard (n : ℕ) (s : ℤ × ℤ) : Prop :=
  0 ≤ s.1 ∧ s.1 < n ∧ 0 ≤ s.2 ∧ s.2 < n

/-- King adjacency: distinct squares at Chebyshev distance at most $1$. -/
def KAdj (a b : ℤ × ℤ) : Prop :=
  a ≠ b ∧ |a.1 - b.1| ≤ 1 ∧ |a.2 - b.2| ≤ 1

/-- The four directions of rook moves. -/
def dirs : List (ℤ × ℤ) :=
  [(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- A rook line from `q` to `s` such that no square strictly between them satisfies `blk`. -/
def Slide (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) : Prop :=
  ∃ d ∈ dirs, ∃ k : ℕ, 1 ≤ k ∧ s = (q.1 + k * d.1, q.2 + k * d.2) ∧
    ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1 + j * d.1, q.2 + j * d.2)

/-- The rook on `q` attacks the square `b`. Only the king `wk` blocks it: the lone king does not
shield the squares behind it. -/
def Attacked (wk q b : ℤ × ℤ) : Prop :=
  Slide (fun s => s = wk) q b

/-- A legal move of the lone king from `bk` to `b`. The case `b = wr` captures the rook. -/
def BMove (n : ℕ) (wk wr bk b : ℤ × ℤ) : Prop :=
  OnBoard n b ∧ KAdj bk b ∧ b ≠ wk ∧ ¬ KAdj b wk ∧ (b = wr ∨ ¬ Attacked wk wr b)

/-- A legal move of the rook side: a king move or a rook move. -/
def WMove (n : ℕ) (wk wr bk wk' wr' : ℤ × ℤ) : Prop :=
  (wr' = wr ∧ OnBoard n wk' ∧ KAdj wk wk' ∧ wk' ≠ wr ∧ wk' ≠ bk ∧ ¬ KAdj wk' bk) ∨
  (wk' = wk ∧ OnBoard n wr' ∧ wr' ≠ wk ∧ wr' ≠ bk ∧
    Slide (fun s => s = wk ∨ s = bk) wr wr')

/-- A legal position. -/
def Legal (n : ℕ) (p : Pos) : Prop :=
  OnBoard n p.wk ∧ OnBoard n p.wr ∧ OnBoard n p.bk ∧
    p.wk ≠ p.wr ∧ p.wr ≠ p.bk ∧ p.wk ≠ p.bk ∧ ¬ KAdj p.wk p.bk ∧
    (p.wtm → ¬ Attacked p.wk p.wr p.bk)

/-- The rook side can force checkmate within `k` ply from `p`. The lone king must not be able to
capture the rook on the way. -/
def MateIn (n : ℕ) : ℕ → Pos → Prop
  | 0, p =>
    ¬ p.wtm ∧ Attacked p.wk p.wr p.bk ∧ ¬ ∃ b, BMove n p.wk p.wr p.bk b
  | k + 1, p =>
    MateIn n k p ∨
      if p.wtm then
        ∃ wk' wr', WMove n p.wk p.wr p.bk wk' wr' ∧
          MateIn n k ⟨wk', wr', p.bk, false⟩
      else
        (∃ b, BMove n p.wk p.wr p.bk b ∧ b ≠ p.wr) ∧
          ∀ b, BMove n p.wk p.wr p.bk b →
            b ≠ p.wr ∧ MateIn n k ⟨p.wk, p.wr, b, true⟩

/-- The eight symmetries of the square, acting on board coordinates. -/
def d4Apply (n : ℕ) (i : Fin 8) (s : ℤ × ℤ) : ℤ × ℤ :=
  let x := s.1
  let y := s.2
  let m : ℤ := (n : ℤ) - 1
  match i.val with
  | 0 => (x, y)
  | 1 => (m - x, y)
  | 2 => (x, m - y)
  | 3 => (m - x, m - y)
  | 4 => (y, x)
  | 5 => (m - y, x)
  | 6 => (y, m - x)
  | _ => (m - y, m - x)

/-- A symmetry of the square applied to a position. The side to move is unchanged. -/
def mapPos (n : ℕ) (i : Fin 8) (p : Pos) : Pos :=
  ⟨d4Apply n i p.wk, d4Apply n i p.wr, d4Apply n i p.bk, p.wtm⟩

/-- The orbit of a position under the symmetries of the square. -/
def orbit (n : ℕ) (p : Pos) : Set Pos :=
  {q | ∃ i : Fin 8, mapPos n i p = q}

/-- A legal position with DTM exactly `k` ply. -/
def HasDTM (n k : ℕ) (p : Pos) : Prop :=
  Legal n p ∧ IsLeast {j | MateIn n j p} k

/-- $A(n,k)$: the number of orbits of positions with DTM `k`. -/
noncomputable def A (n k : ℕ) : ℕ :=
  {o : Set Pos | ∃ p, HasDTM n k p ∧ o = orbit n p}.ncard

@[category test, AMS 5]
theorem kAdj_example : KAdj (0, 0) (1, 1) := by
  unfold KAdj
  decide

@[category test, AMS 5]
theorem not_kAdj_example : ¬ KAdj (0, 0) (2, 1) := by
  unfold KAdj
  decide

/--
"Conjecture 1: If $A(n+1,k)$ is nonzero, it is always greater than $A(n,k)$."
-/
@[category research open, AMS 5]
theorem conjecture_1 (n k : ℕ) (hn : 3 ≤ n) (h : A (n + 1) k ≠ 0) : A n k < A (n + 1) k := by
  sorry

end OeisA358339
