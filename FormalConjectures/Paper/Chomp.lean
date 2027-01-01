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
# Chomp

Chomp is an impartial combinatorial game introduced by David Gale in 1974 (independently of Fred
Schuh's 1952 divisor game). Played on an $m \times n$ grid with a poisoned corner at $(0, 0)$, players
alternate choosing a remaining square $(r, c)$ and removing all squares $(x, y)$ with $r \le x$ and
$c \le y$; the player forced to take $(0, 0)$ loses.

* **Existence of winning strategies.** By Gale's strategy-stealing argument, the first player wins on
  every finite rectangle strictly larger than $1 \times 1$, though the proof is non-constructive.
  Explicit winning opening moves are elementary for $n \times n$ and $2 \times n$ boards.
* **Uniqueness of winning opening moves.** Gale observed that winning opening moves appear unique
  on $3 \times n$ boards and asked whether uniqueness holds in general. Ken Thompson and M. Beeler
  found the counterexample $8 \times 10$, and Erez Sheiner (2026) gave a preprint proof of the
  three-row case for all $n \ge 1$.
* **Infinite 3D Chomp.** Gale offered a 200 USD prize for determining whether Chomp played on the
  infinite poset $\mathbb{N}^3$ under coordinatewise order is a first-player win.

*References:*

* [The game of Chomp](https://www.win.tue.nl/~aeb/games/chomp.html), A. E. Brouwer
* [Wikipedia: Chomp](https://en.wikipedia.org/wiki/Chomp)
* D. Gale, *A curious Nim-type game*, Amer. Math. Monthly 81 (1974), 876–879
* D. Gale, *Mathematical Entertainments*, Math. Intelligencer 15(3) (1993), 59–60; 18(3) (1996), 26
* E. R. Berlekamp, J. H. Conway, R. K. Guy, *Winning Ways*, Academic Press (1982), 598–601
* [Unique Winning Opening Move in Three-Row Chomp](https://arxiv.org/abs/2605.23837), E. Sheiner (2026)
-/

@[expose] public section

namespace Chomp

/-- Full $m \times n$ rectangular Chomp board $\{0, \dots, m - 1\} \times \{0, \dots, n - 1\}$,
with poison square at $(0, 0)$. -/
def rect (m n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range m ×ˢ Finset.range n

/-- Chomp move at `sq`: removes every square `(r, c)` with `sq.1 ≤ r ∧ sq.2 ≤ c`. -/
def chomp (B : Finset (ℕ × ℕ)) (sq : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  B.filter (fun p => ¬ (sq.1 ≤ p.1 ∧ sq.2 ≤ p.2))

/-- First-player winning position in finite Chomp: there exists a non-poison square `sq ∈ B`
leaving a losing position `chomp B sq`. -/
def Winning (B : Finset (ℕ × ℕ)) : Prop :=
  ∃ sq : ℕ × ℕ, ∃ _hsq : sq ∈ B, sq ≠ (0, 0) ∧ ¬ Winning (chomp B sq)
termination_by B.card
decreasing_by
  exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨sq, _hsq, by simp⟩)

@[category test, AMS 91]
theorem not_winning_singleton : ¬ Winning (rect 1 1) := by
  rw [Winning]
  rintro ⟨sq, hsq, hne, -⟩
  simp [rect] at hsq
  exact hne hsq

@[category test, AMS 91]
theorem winning_two_by_one : Winning (rect 2 1) := by
  rw [Winning]
  refine ⟨(1, 0), by simp [rect], by decide, ?_⟩
  have h : chomp (rect 2 1) (1, 0) = rect 1 1 := by decide
  rw [h]
  exact not_winning_singleton

/-- Top-corner absorption: removing `(m - 1, n - 1)` first does not change the board remaining
after any move `sq ∈ rect m n`. -/
@[category API, AMS 5 91]
theorem chomp_idem_top (m n : ℕ) (sq : ℕ × ℕ) (hsq : sq ∈ rect m n) :
    chomp (chomp (rect m n) (m - 1, n - 1)) sq = chomp (rect m n) sq := by
  ext p
  simp only [chomp, Finset.mem_filter, rect, Finset.mem_product, Finset.mem_range] at hsq ⊢
  omega

/-- **Gale's Theorem**: in finite $m \times n$ Chomp with $(m, n) \ne (1, 1)$, the first player has
a winning strategy. -/
@[category research solved, AMS 5 91]
theorem rect_winning (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : (m, n) ≠ (1, 1)) :
    Winning (rect m n) := by
  rw [Winning]
  by_cases h : Winning (chomp (rect m n) (m - 1, n - 1))
  · rw [Winning] at h
    obtain ⟨sq, hs, hne', hw⟩ := h
    have hsq := (Finset.mem_filter.mp hs).1
    rw [chomp_idem_top m n sq hsq] at hw
    exact ⟨sq, hsq, hne', hw⟩
  · refine ⟨(m - 1, n - 1), by simp [rect]; omega, ?_, h⟩
    simp only [ne_eq, Prod.mk.injEq] at hne ⊢
    omega

/-- For any $n \times n$ Chomp board with $n \ge 2$, removing $(1, 1)$ (leaving an L-shaped board
of two equal arms) is a winning opening move. -/
@[category textbook, AMS 5 91]
theorem square_winning_move (n : ℕ) (hn : 2 ≤ n) :
    ¬ Winning (chomp (rect n n) (1, 1)) := by
  sorry

/-- For any $2 \times n$ Chomp board with $n \ge 2$, removing $(1, n - 1)$ (leaving two rows of
lengths $n$ and $n - 1$) is a winning opening move. -/
@[category textbook, AMS 5 91]
theorem two_by_n_winning_move (n : ℕ) (hn : 2 ≤ n) :
    ¬ Winning (chomp (rect 2 n) (1, n - 1)) := by
  sorry

/-- Thompson and Beeler's counterexample to Gale's general uniqueness question: on the
$8 \times 10$ Chomp board, the winning opening move is not unique. -/
@[category research solved, AMS 5 91]
theorem not_unique_winning_move_8_10 :
    ¬ ∃! sq : ℕ × ℕ, sq ∈ rect 8 10 ∧ sq ≠ (0, 0) ∧ ¬ Winning (chomp (rect 8 10) sq) := by
  sorry

/-- Every legal move from a losing board gives a winning board. -/
@[category API, AMS 5 91]
theorem winning_of_move {B C : Finset (ℕ × ℕ)} (h : ¬ Winning B) (sq : ℕ × ℕ)
    (hs : sq ∈ B) (hne : sq ≠ (0, 0)) (he : chomp B sq = C) : Winning C := by
  by_contra hc
  apply h
  rw [Winning]
  exact ⟨sq, hs, hne, he.symm ▸ hc⟩

/-- Three rows of lengths $n$, $t$, $c$ when $c \le t \le n$. -/
private def rows (n t c : ℕ) := chomp (chomp (rect 3 n) (1, t)) (2, c)

-- Reduce board membership and equality to inequalities on row and column indices.
local macro "board_arith" : tactic => `(tactic|
  (try apply Finset.ext
   intros
   simp only [rows, chomp, rect, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
     Finset.mem_Ioc, Finset.mem_Ioo, ne_eq, Prod.mk.injEq] at * <;> omega))

/-- If cutting the second row to $a$ wins, cutting the third row to $b < a$ leaves a
winning position for the opponent. The argument adapts the counting method from
[Sheiner, Sections 3 and 4](https://arxiv.org/abs/2605.23837). -/
@[category API, AMS 5 91]
theorem winning_after_third_row_cut {n a b : ℕ} (ha : a < n) (hb : b < a)
    (h : ¬ Winning (chomp (rect 3 n) (1, a))) : Winning (chomp (rect 3 n) (2, b)) := by
  classical
  by_contra h'
  -- Find the largest q for which every board (n, q, c) with c ≤ b is winning.
  let gap (t : ℕ) := ∀ c ≤ b, Winning (rows n t c)
  have hg : gap a := by
    intro c hc
    apply winning_of_move h (2, c) <;> board_arith
  let q := Nat.findGreatest gap n
  have haq : a ≤ q := Nat.le_findGreatest ha.le hg
  have hq : gap q := Nat.findGreatest_spec ha.le hg
  have hqn : q < n := by
    refine lt_of_le_of_ne (Nat.findGreatest_le n) fun he ↦ h' ?_
    convert hq b le_rfl using 1; board_arith
  -- Each t in (q,n] forces a losing board with a distinct first row length in (q,n).
  have step (t : ↥(Finset.Ioc q n)) : ∃ c m : ℕ, m ∈ Finset.Ioo q n ∧
      c ≤ b ∧ ¬ Winning (rows n t c) ∧ ¬ Winning (rows m q c) := by
    obtain ⟨ht, htn⟩ := Finset.mem_Ioc.mp t.property
    have ht' : ¬ gap t := Nat.findGreatest_is_greatest ht htn
    simp only [gap, not_forall] at ht'
    obtain ⟨c, hc, hl⟩ := ht'
    have hw := hq c hc
    rw [Winning] at hw
    obtain ⟨⟨r, m⟩, hs, hne, hw⟩ := hw
    -- A third-row cut stays in the gap. A cut reaching q also works on (n, t, c).
    by_cases hr : r = 2
    · refine (hw ?_).elim
      convert hq m (by board_arith) using 1; board_arith
    by_cases hm : r = 1 ∨ m ≤ q
    · refine (hw ?_).elim
      apply winning_of_move hl (r, m) <;> board_arith
    refine ⟨c, m, by board_arith, hc, hl, ?_⟩
    convert hw using 2; board_arith
  choose c m hm hs using step
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t => (⟨m t, hm t⟩ : ↥(Finset.Ioo q n))) (by simp; omega)
  -- Equal first rows force equal third rows, which in turn force equal middle rows.
  have heq : m i = m j := congrArg Subtype.val he
  obtain ⟨hci, hli, hwi⟩ := hs i
  obtain ⟨hcj, hlj, hwj⟩ := hs j
  have hi := i.property
  have hj := j.property
  have hmi := hm i
  rcases lt_trichotomy (c i) (c j) with hlt | hec | hgt
  · refine hwi (winning_of_move hwj (2, c i) ?_ ?_ ?_) <;> board_arith
  · rcases lt_or_gt_of_ne (mt Subtype.ext hij) with hlt | hgt
    · refine hli (winning_of_move hlj (1, i.val) ?_ ?_ ?_) <;> board_arith
    · refine hlj (winning_of_move hli (1, j.val) ?_ ?_ ?_) <;> board_arith
  · refine hwj (winning_of_move hwi (2, c j) ?_ ?_ ?_) <;> board_arith

/-- Every $3 \times n$ Chomp rectangle ($n \ge 1$) has a unique winning opening move.
Gale reported this for $n \le 100$ in 1974. The general three-row result is
[Sheiner, Theorem 1.1](https://arxiv.org/abs/2605.23837). -/
@[category research solved, AMS 5 91]
theorem three_row_unique_winning_move (n : ℕ) (hn : 1 ≤ n) :
    ∃! sq : ℕ × ℕ, sq ∈ rect 3 n ∧ sq ≠ (0, 0) ∧ ¬ Winning (chomp (rect 3 n) sq) := by
  have hw := rect_winning 3 n (by decide) hn (by simp)
  rw [Winning] at hw
  obtain ⟨⟨t, b⟩, hb, hnb, hlb⟩ := hw
  refine ⟨(t, b), ⟨hb, hnb, hlb⟩, ?_⟩
  rintro ⟨r, a⟩ ⟨ha, hna, hla⟩
  wlog hrt : r ≤ t generalizing r a t b
  · exact (this r a ha hna hla t b hb hnb hlb (by omega)).symm
  by_contra hne
  by_cases hr : r = 0
  · apply hla
    convert rect_winning 3 a (by decide) (by board_arith) (by simp) using 1
    board_arith
  by_cases hab : a ≤ b
  · apply hla
    apply winning_of_move hlb (r, a) <;> board_arith
  by_cases ht : r = t
  · apply hlb
    apply winning_of_move hla (t, b) <;> board_arith
  obtain rfl : r = 1 := by board_arith
  obtain rfl : t = 2 := by board_arith
  exact hlb (winning_after_third_row_cut (by board_arith) (by omega) hla)

/-- First-player winning position in infinite 3D Chomp on $\mathbb{N}^3$ after removing the
upper cones above all points in `S`. Since every play terminates in finitely many steps by
Dickson's lemma, a well-founded strategy tree characterizes first-player wins on $\mathbb{N}^3$. -/
inductive Winning3D : Finset (ℕ × ℕ × ℕ) → Prop
  | win {S : Finset (ℕ × ℕ × ℕ)} (p : ℕ × ℕ × ℕ)
      (hp0 : p ≠ (0, 0, 0))
      (hp : ∀ m ∈ S, ¬ (m.1 ≤ p.1 ∧ m.2.1 ≤ p.2.1 ∧ m.2.2 ≤ p.2.2))
      (hreply : ∀ q : ℕ × ℕ × ℕ, q ≠ (0, 0, 0) →
        (∀ m ∈ insert p S, ¬ (m.1 ≤ q.1 ∧ m.2.1 ≤ q.2.1 ∧ m.2.2 ≤ q.2.2)) →
        Winning3D (insert q (insert p S))) :
      Winning3D S

@[category test, AMS 91]
theorem not_winning3D_only_poison :
    ¬ Winning3D {(1, 0, 0), (0, 1, 0), (0, 0, 1)} := by
  intro h
  cases h with
  | win p hp0 hp _ =>
    have h1 := hp (1, 0, 0) (by decide)
    have h2 := hp (0, 1, 0) (by decide)
    have h3 := hp (0, 0, 1) (by decide)
    rcases p with ⟨x, y, z⟩
    simp at h1 h2 h3
    have hxyz : x = 0 ∧ y = 0 ∧ z = 0 := by omega
    exact hp0 (by simp [hxyz])

@[category test, AMS 91]
theorem winning3D_two_height_stick :
    Winning3D {(1, 0, 0), (0, 1, 0), (0, 0, 2)} := by
  refine .win (0, 0, 1) (by decide) (by decide) ?_
  intro q hq0 hq
  exfalso
  have h1 := hq (0, 0, 1) (by decide)
  have h2 := hq (1, 0, 0) (by decide)
  have h3 := hq (0, 1, 0) (by decide)
  rcases q with ⟨x, y, z⟩
  simp at h1 h2 h3
  have hxyz : x = 0 ∧ y = 0 ∧ z = 0 := by omega
  exact hq0 (by simp [hxyz])

/-- Is infinite 3D Chomp on $\mathbb{N}^3$ (with coordinatewise order and poison at $(0, 0, 0)$) a
first-player win? David Gale offered a 200 USD prize for answering this question. -/
@[category research open, question, AMS 5 91]
theorem gale_3d_chomp : Winning3D ∅ := by
  sorry

end Chomp
