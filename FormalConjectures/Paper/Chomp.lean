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
  have h_t_mem : (m - 1, n - 1) ∈ rect m n := by
    have hm' : m - 1 < m := by omega
    have hn' : n - 1 < n := by omega
    show (m - 1, n - 1) ∈ Finset.range m ×ˢ Finset.range n
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm', Finset.mem_range.mpr hn'⟩

  have h_t_ne_zero : (m - 1, n - 1) ≠ (0, 0) := by
    intro h
    have h1 : m - 1 = 0 := congrArg Prod.fst h
    have h2 : n - 1 = 0 := congrArg Prod.snd h
    apply hne
    have hm1 : m = 1 := by omega
    have hn1 : n = 1 := by omega
    rw [hm1, hn1]

  have h_main : Winning (rect m n) := by
    by_cases h : Winning (chomp (rect m n) (m - 1, n - 1))
    · rw [Winning] at h
      obtain ⟨sq, hsq_mem, hsq_ne_zero, hsq_not_win⟩ := h
      have hsq_rect : sq ∈ rect m n := (Finset.mem_filter.mp hsq_mem).1
      have hsq_idem : chomp (chomp (rect m n) (m - 1, n - 1)) sq = chomp (rect m n) sq :=
        chomp_idem_top m n sq hsq_rect
      have hsq_not_win' : ¬ Winning (chomp (rect m n) sq) := by
        rw [← hsq_idem]
        exact hsq_not_win
      rw [Winning]
      exact ⟨sq, hsq_rect, hsq_ne_zero, hsq_not_win'⟩
    · rw [Winning]
      exact ⟨(m - 1, n - 1), h_t_mem, h_t_ne_zero, h⟩
  exact h_main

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

/-- Every $3 \times n$ Chomp rectangle ($n \ge 1$) has a unique winning opening move (observed by
Gale in 1974; a preprint proof is given in [Sheiner, 2026](https://arxiv.org/abs/2605.23837)). -/
@[category research open, AMS 5 91]
theorem three_row_unique_winning_move (n : ℕ) (hn : 1 ≤ n) :
    ∃! sq : ℕ × ℕ, sq ∈ rect 3 n ∧ sq ≠ (0, 0) ∧ ¬ Winning (chomp (rect 3 n) sq) := by
  sorry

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
