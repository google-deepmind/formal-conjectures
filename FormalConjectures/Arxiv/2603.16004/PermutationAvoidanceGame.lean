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
# A permutation avoidance game

In the impartial game PAP with pattern length `k`, a position is a set `X` of permutations of
`{1, …, n}`. A move chooses a pattern `p` of length `k` contained in at least one permutation of `X`
and replaces `X` by the permutations in `X` that avoid `p`. The player who cannot move loses. The
game starts from the set of all permutations of length `n`.

The paper shows that the second player wins by replying with the reverse of the last pattern when
`k = 3` or `k = 4` and `n ≥ 10`, and conjectures that the second player wins for every `k ≥ 3` once
`n` is large enough.

*Reference:* [arxiv/2603.16004](https://arxiv.org/abs/2603.16004)
**A Permutation Avoidance Game with Reverse Replies and Monotone Traps**
by *Henning Ulfarsson*
-/

@[expose] public section

namespace Arxiv.«2603.16004»

/-- A permutation `σ` of `Fin n` contains a pattern `p` of length `k` if some `k` positions of `σ`,
read left to right, are order-isomorphic to `p`. -/
def Contains {n k : ℕ} (σ : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin k)) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ i j, p i < p j ↔ σ (f i) < σ (f j)

/-- The positions reachable in one move from `X` when the pattern length is `k`: choose a pattern
contained in some permutation of `X` and keep the permutations of `X` that avoid it. -/
def moves (n k : ℕ) (X : Set (Equiv.Perm (Fin n))) : Set (Set (Equiv.Perm (Fin n))) :=
  {Y | ∃ p : Equiv.Perm (Fin k), (∃ σ ∈ X, Contains σ p) ∧ Y = {σ ∈ X | ¬ Contains σ p}}

mutual

/-- A `P`-position: the player to move loses, so every move leads to an `N`-position. -/
inductive IsPPosition (n k : ℕ) : Set (Equiv.Perm (Fin n)) → Prop
  | intro (X : Set (Equiv.Perm (Fin n))) (h : ∀ Y ∈ moves n k X, IsNPosition n k Y) :
      IsPPosition n k X

/-- An `N`-position: the player to move wins, so some move leads to a `P`-position. -/
inductive IsNPosition (n k : ℕ) : Set (Equiv.Perm (Fin n)) → Prop
  | intro (X Y : Set (Equiv.Perm (Fin n))) (hY : Y ∈ moves n k X) (h : IsPPosition n k Y) :
      IsNPosition n k X

end

/-- For every pattern length `k ≥ 3`, the second player wins the game started from all permutations
of length `n`, for all sufficiently large `n`. -/
@[category research open, AMS 5 91]
theorem second_player_wins (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀, ∀ n ≥ n₀, IsPPosition n k Set.univ := by
  sorry

end Arxiv.«2603.16004»
