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
# Optimal payout in the two-basket coin game

Start with two empty baskets and one coin of each value $1,\ldots,n$. Each turn selects
a basket independently and uniformly. The player then chooses a remaining coin to put
in that basket. After the last turn the player keeps the richer basket. For $n\ge 1$,
the optimal expected payout is $a(n)/2^{n-1}$.

*References:*
- [A391791](https://oeis.org/A391791)
-/

@[expose] public section

namespace OeisA391791

/-- Sum the optimal payouts over all future basket selections, with as many turns as coins.
For each possible selection, maximize over coins after learning the selected basket.
The selected basket is placed first in the recursive call. -/
def continuation : ℕ → List ℕ → ℕ → ℕ → ℕ
  | 0, _, x, y => max x y
  | r + 1, coins, x, y =>
      let best (chosen other : ℕ) :=
        (coins.map fun c => continuation r (coins.erase c) (chosen + c) other).foldl max 0
      best x y + best y x

/-- The total payout over $2^{n-1}$ continuations after opening with coin $c$.
The first selected basket can be fixed by symmetry. An unavailable coin scores zero. -/
def openingScore (n c : ℕ) : ℕ :=
  let coins := List.range' 1 n
  if c ∈ coins then continuation (n - 1) (coins.erase c) c 0 else 0

/-- The largest opening score, extended by zero for an empty game. -/
def a (n : ℕ) : ℕ := ((List.range' 1 n).map (openingScore n)).foldl max 0

@[category test, AMS 60 91]
theorem a_1 : a 1 = 1 := by decide

@[category test, AMS 60 91]
theorem a_2 : a 2 = 5 := by decide

@[category test, AMS 60 91]
theorem a_3 : a 3 = 20 := by decide +kernel

@[category test, AMS 60 91]
theorem a_4 : a 4 = 65 := by decide +kernel

@[category test, AMS 60 91]
theorem a_5 : a 5 = 190 := by decide +kernel

@[category test, AMS 60 91]
theorem a_0 : a 0 = 0 := by decide

/-- Exchanging the two baskets preserves the total payout. -/
@[category API, AMS 60 91]
theorem continuation_comm (r : ℕ) (coins : List ℕ) (x y : ℕ) :
    continuation r coins x y = continuation r coins y x := by
  cases r with
  | zero => exact max_comm x y
  | succ r =>
      rw [continuation, continuation]
      exact Nat.add_comm _ _

/-- Either opening is optimal with two coins. -/
@[category test, AMS 60 91]
theorem tied_openings : openingScore 2 1 = a 2 ∧ openingScore 2 2 = a 2 := by decide

/-- Neither zero nor a value above the largest coin is available. -/
@[category test, AMS 60 91]
theorem unavailable_openings : openingScore 3 0 = 0 ∧ openingScore 3 4 = 0 := by decide

/-- The middle coin strictly beats both alternatives with three coins. -/
@[category test, AMS 60 91]
theorem three_coin_openings :
    openingScore 3 1 = 19 ∧ openingScore 3 2 = 20 ∧ openingScore 3 3 = 19 := by decide +kernel

/-- The two optimal second moves in the example give conditional payouts $11/2$ and $9/2$. -/
@[category test, AMS 60 91]
theorem three_coin_continuations :
    continuation 1 [1] 5 0 = 11 ∧ continuation 1 [3] 1 2 = 9 := by decide

/-- The proposed opening is an available coin throughout the conjectured range. -/
@[category test, AMS 60 91]
theorem proposed_coin_bounds (n : ℕ) (hn : 9 < n) :
    1 ≤ (n + 3) / 2 ∧ (n + 3) / 2 ≤ n := by omega

/--
"Conjecture: For n>9 the optimal strategy is to put coin floor((n+3)/2) in the first basket."
— Ruediger Jehn, [A391791](https://oeis.org/A391791).
-/
@[category research open, AMS 60 91]
theorem optimal_opening (n : ℕ) (hn : 9 < n) :
    openingScore n ((n + 3) / 2) = a n := by
  sorry

end OeisA391791
