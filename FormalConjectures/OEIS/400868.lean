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
# Endless deals in War with the losing card returned first

Deal the cards $1,\ldots,n$ alternately to two players. Each turn the higher of the two
top cards wins. The winner places the losing card and then the winning card at the bottom
of their pile. A player with no cards loses. The sequence $a(n)$ counts the permutations
of the deck for which play never ends. The official offset is $1$.

*References:*
- [A400868](https://oeis.org/A400868)
- [A400411](https://oeis.org/A400411) for the opposite return order
-/

@[expose] public section

namespace OeisA400868

/-- The two piles, each listed from top to bottom. -/
abbrev Position := List ℕ × List ℕ

/-- Deal alternately, starting with player one. -/
def deal : List ℕ → Position
  | [] => ([], [])
  | x :: xs =>
      let piles := deal xs
      (x :: piles.2, piles.1)

/-- Play one turn on distinct cards. An empty pile ends the game. -/
def turn : Position → Option Position
  | (x :: xs, y :: ys) =>
      if y < x then some (xs ++ [y, x], ys) else some (xs, ys ++ [x, y])
  | _ => none

/-- Look for a repeated nonterminal position within the given number of observations. -/
def repeats : ℕ → Position → List Position → Bool
  | 0, _, _ => false
  | fuel + 1, p, seen =>
      match turn p with
      | none => false
      | some q => seen.contains p || repeats fuel q (p :: seen)

/-- Count endless deals. A position is determined by a permutation and a cut, so there
are at most $(n+1)n!$ positions. Any longer play must repeat a position. -/
def a (n : ℕ) : ℕ :=
  let decks := ((List.range n).map (· + 1)).permutations'
  decks.countP fun deck => repeats ((n + 1).factorial + 1) (deal deck) []

@[category test, AMS 5 91]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 5 91]
theorem a_2 : a 2 = 0 := by decide

@[category test, AMS 5 91]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 5 91]
theorem a_4 : a 4 = 0 := by decide +kernel

@[category test, AMS 5 91]
theorem a_5 : a 5 = 64 := by decide +kernel

/-- The empty deck lies outside the official domain. -/
@[category test, AMS 5 91]
theorem a_0 : a 0 = 0 := by decide

/-- Player one gets the extra card if the deck size is odd. -/
@[category API, AMS 5 91]
theorem deal_lengths (deck : List ℕ) :
    (deal deck).1.length = (deck.length + 1) / 2 ∧ (deal deck).2.length = deck.length / 2 := by
  induction deck with
  | nil => decide
  | cons x xs ih =>
      simp only [deal, List.length_cons]
      omega

/-- Either player having an empty pile ends the game. -/
@[category test, AMS 5 91]
theorem turn_empty (xs : List ℕ) : turn ([], xs) = none ∧ turn (xs, []) = none := by
  cases xs <;> exact ⟨rfl, rfl⟩

/-- The deal in the OEIS example returns to its starting position after two turns. -/
@[category test, AMS 5 91]
theorem three_card_cycle :
    deal [1, 2, 3] = ([1, 3], [2]) ∧
    turn ([1, 3], [2]) = some ([3], [1, 2]) ∧
    turn ([3], [1, 2]) = some ([1, 3], [2]) := by decide

/-- Reversing the deck in the example gives player one all the cards in one turn. -/
@[category test, AMS 5 91]
theorem three_card_win : turn (deal [3, 2, 1]) = some ([1, 2, 3], []) := by decide

/--
"Conjecture: a(n) = 0 exactly when n is a power of 2."
— Daniel Okwor, [A400868](https://oeis.org/A400868).
-/
@[category research open, AMS 5 91]
theorem no_endless_deals_iff_power_of_two (n : ℕ) (hn : 1 ≤ n) :
    a n = 0 ↔ ∃ k : ℕ, n = 2 ^ k := by
  sorry

end OeisA400868
