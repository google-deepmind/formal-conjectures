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

/-! ### Initial terms

To evaluate `A`, we decide `MateIn` by restricting its quantifiers to the board, and we count
orbits through the finite set of the images of a position under the symmetries. -/

section Terms

deriving instance DecidableEq for Pos

/-- The board as a finite set of squares. -/
private def board (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range n ×ˢ Finset.range n).image fun x => ((x.1 : ℤ), (x.2 : ℤ))

@[category API, AMS 5]
private lemma mem_board {n : ℕ} {s : ℤ × ℤ} : s ∈ board n ↔ OnBoard n s := by
  simp only [board, OnBoard, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists, Prod.ext_iff]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, h1, h2⟩
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨s.1.toNat, s.2.toNat, by omega⟩

/-- A rook line from `q` to `s` has length at most this bound. -/
private def slideBound (q s : ℤ × ℤ) : ℕ :=
  (s.1 - q.1).natAbs + (s.2 - q.2).natAbs + 1

private instance (blk : ℤ × ℤ → Prop) [DecidablePred blk] (q s : ℤ × ℤ) :
    Decidable (Slide blk q s) :=
  decidable_of_iff (∃ d ∈ dirs, ∃ k < slideBound q s, 1 ≤ k ∧
      s = (q.1 + k * d.1, q.2 + k * d.2) ∧
        ∀ j < k, 1 ≤ j → ¬ blk (q.1 + j * d.1, q.2 + j * d.2)) <| by
    refine ⟨fun ⟨d, hd, k, _, h1, hs, h⟩ => ⟨d, hd, k, h1, hs, fun j h1 hj => h j hj h1⟩,
      fun ⟨d, hd, k, h1, hs, h⟩ => ⟨d, hd, k, ?_, h1, hs, fun j hj h1 => h j h1 hj⟩⟩
    simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp [slideBound, hs]

private instance (wk q b : ℤ × ℤ) : Decidable (Attacked wk q b) :=
  inferInstanceAs (Decidable (Slide _ _ _))

private instance (a b : ℤ × ℤ) : Decidable (KAdj a b) := inferInstanceAs (Decidable (_ ∧ _))

private instance (n : ℕ) (s : ℤ × ℤ) : Decidable (OnBoard n s) :=
  inferInstanceAs (Decidable (_ ∧ _))

private instance (n : ℕ) (wk wr bk b : ℤ × ℤ) : Decidable (BMove n wk wr bk b) :=
  inferInstanceAs (Decidable (_ ∧ _))

private instance (n : ℕ) (wk wr bk wk' wr' : ℤ × ℤ) : Decidable (WMove n wk wr bk wk' wr') :=
  inferInstanceAs (Decidable (_ ∨ _))

private instance (n : ℕ) (p : Pos) : Decidable (Legal n p) :=
  inferInstanceAs (Decidable (_ ∧ _))

@[category API, AMS 5]
private lemma bMove_board {n : ℕ} {wk wr bk b : ℤ × ℤ} (h : BMove n wk wr bk b) : b ∈ board n :=
  mem_board.2 h.1

/-- A move of the rook side moves either the king or the rook to a square on the board. -/
@[category API, AMS 5]
private lemma exists_wMove {n : ℕ} {wk wr bk : ℤ × ℤ} (P : ℤ × ℤ → ℤ × ℤ → Prop) :
    (∃ a b, WMove n wk wr bk a b ∧ P a b) ↔
      (∃ a ∈ board n, WMove n wk wr bk a wr ∧ P a wr) ∨
        ∃ b ∈ board n, WMove n wk wr bk wk b ∧ P wk b := by
  constructor
  · rintro ⟨a, b, h, hP⟩
    obtain ⟨rfl, ha, -⟩ | ⟨rfl, hb, -⟩ := id h
    exacts [.inl ⟨a, mem_board.2 ha, h, hP⟩, .inr ⟨b, mem_board.2 hb, h, hP⟩]
  · rintro (⟨a, -, h⟩ | ⟨b, -, h⟩) <;> exact ⟨_, _, h⟩

private def decMateIn (n : ℕ) : (k : ℕ) → (p : Pos) → Decidable (MateIn n k p)
  | 0, p => decidable_of_iff
      (¬ p.wtm ∧ Attacked p.wk p.wr p.bk ∧ ¬ ∃ b ∈ board n, BMove n p.wk p.wr p.bk b) <| by
    simp only [MateIn]
    exact and_congr_right' <| and_congr_right' <| not_congr
      ⟨fun ⟨b, _, h⟩ => ⟨b, h⟩, fun ⟨b, h⟩ => ⟨b, bMove_board h, h⟩⟩
  | k + 1, p =>
    have := decMateIn n k
    decidable_of_iff (MateIn n k p ∨ if p.wtm then
        (∃ a ∈ board n, WMove n p.wk p.wr p.bk a p.wr ∧ MateIn n k ⟨a, p.wr, p.bk, false⟩) ∨
          ∃ b ∈ board n, WMove n p.wk p.wr p.bk p.wk b ∧ MateIn n k ⟨p.wk, b, p.bk, false⟩
      else
        (∃ b ∈ board n, BMove n p.wk p.wr p.bk b ∧ b ≠ p.wr) ∧
          ∀ b ∈ board n, BMove n p.wk p.wr p.bk b →
            b ≠ p.wr ∧ MateIn n k ⟨p.wk, p.wr, b, true⟩) <| by
    simp only [MateIn]
    rw [exists_wMove (fun a b => MateIn n k ⟨a, b, p.bk, false⟩)]
    refine or_congr_right ?_
    split
    · rfl
    · exact and_congr ⟨fun ⟨b, _, h⟩ => ⟨b, h⟩, fun ⟨b, h⟩ => ⟨b, bMove_board h.1, h⟩⟩
        ⟨fun h b hb => h b (bMove_board hb) hb, fun h b _ => h b⟩

private instance (n k : ℕ) (p : Pos) : Decidable (MateIn n k p) := decMateIn n k p

private instance (n k : ℕ) (p : Pos) : Decidable (HasDTM n k p) :=
  decidable_of_iff (Legal n p ∧ MateIn n k p ∧ ∀ j < k, ¬ MateIn n j p) <| by
    simp only [HasDTM, IsLeast, lowerBounds, Set.mem_ofPred_eq]
    exact and_congr_right' <| and_congr_right'
      ⟨fun h j hj => not_lt.1 fun h' => h j h' hj, fun h j hj hj' => absurd hj (not_lt.2 (h hj'))⟩

/-- All positions with the three pieces on the board. -/
private def allPos (n : ℕ) : Finset Pos :=
  (board n ×ˢ board n ×ˢ board n ×ˢ (Finset.univ : Finset Bool)).map
    ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩, by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ⟨⟩; rfl⟩

/-- The orbit of a position as a finite set. -/
private def orbitFin (n : ℕ) (p : Pos) : Finset Pos :=
  Finset.univ.image fun i => mapPos n i p

@[category API, AMS 5]
private lemma A_eq_card (n k : ℕ) :
    A n k = (((allPos n).filter (HasDTM n k)).image (orbitFin n)).card := by
  have : {o : Set Pos | ∃ p, HasDTM n k p ∧ o = orbit n p} =
      (fun F : Finset Pos => (F : Set Pos)) ''
        ↑(((allPos n).filter (HasDTM n k)).image (orbitFin n)) := by
    ext o
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_image, Finset.coe_filter,
      exists_exists_and_eq_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p, ⟨?_, hp⟩, ?_⟩
      · obtain ⟨⟨h1, h2, h3, -⟩, -⟩ := hp
        simp only [allPos, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨(p.wk, p.wr, p.bk, p.wtm), ⟨mem_board.2 h1, mem_board.2 h2, mem_board.2 h3⟩, rfl⟩
      · ext q; simp [orbitFin, orbit]
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨p, hp, by ext q; simp [orbitFin, orbit]⟩
  rw [A, this, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

-- The tests below check all `2 * n ^ 6` placements of the pieces in the kernel.

@[category test, AMS 5]
theorem a_3_0 : A 3 0 = 2 := by
  rw [A_eq_card]
  decide +kernel

@[category test, AMS 5]
theorem a_3_1 : A 3 1 = 4 := by
  rw [A_eq_card]
  decide +kernel

@[category test, AMS 5]
theorem a_4_0 : A 4 0 = 5 := by
  rw [A_eq_card]
  decide +kernel

end Terms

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
