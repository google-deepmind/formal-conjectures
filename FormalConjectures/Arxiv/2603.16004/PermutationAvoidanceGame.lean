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

In the impartial game PAP with pattern length $k$, a position is a set $X$ of permutations of
$\{1, \dots, n\}$. A move chooses a pattern $p$ of length $k$ contained in at least one permutation
of $X$ and replaces $X$ by the permutations in $X$ that avoid $p$. The player who cannot move loses.
The game starts from the set of all permutations of length $n$.

The paper shows that the second player wins by replying with the reverse of the last pattern when
$k = 3$ or $k = 4$ and $n \ge 10$, and conjectures that the second player wins for every $k \ge 3$
once $n$ is large enough. Scott Brown proved both Conjecture 2.9 and its consequence for all
$k \ge 3$ ([PALOMAR-2026-12-25-000073](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000073)).

*Reference:* [arxiv/2603.16004](https://arxiv.org/abs/2603.16004)
**A Permutation Avoidance Game with Reverse Replies and Monotone Traps**
by *Henning Ulfarsson*
-/

@[expose] public section

namespace Arxiv.«2603.16004»

/-- A permutation $\sigma$ of `Fin n` contains a pattern `p` of length `k` if some `k` positions of
$\sigma$, read left to right, are order-isomorphic to `p`. -/
def Contains {n k : ℕ} (σ : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin k)) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ i j, p i < p j ↔ σ (f i) < σ (f j)

/-- The positions reachable in one move from `X` when the pattern length is `k`: choose a pattern
contained in some permutation of `X` and keep the permutations of `X` that avoid it. -/
def moves (n k : ℕ) (X : Set (Equiv.Perm (Fin n))) : Set (Set (Equiv.Perm (Fin n))) :=
  {Y | ∃ p : Equiv.Perm (Fin k), (∃ σ ∈ X, Contains σ p) ∧ Y = {σ ∈ X | ¬ Contains σ p}}

mutual

/-- A $P$-position: the player to move loses, so every move leads to an $N$-position. -/
inductive IsPPosition (n k : ℕ) : Set (Equiv.Perm (Fin n)) → Prop
  | intro (X : Set (Equiv.Perm (Fin n))) (h : ∀ Y ∈ moves n k X, IsNPosition n k Y) :
      IsPPosition n k X

/-- An $N$-position: the player to move wins, so some move leads to a $P$-position. -/
inductive IsNPosition (n k : ℕ) : Set (Equiv.Perm (Fin n)) → Prop
  | intro (X Y : Set (Equiv.Perm (Fin n))) (hY : Y ∈ moves n k X) (h : IsPPosition n k Y) :
      IsNPosition n k X

end

/-- The reverse of a pattern: the pattern read from right to left. -/
def reversePattern {k : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) :=
  Fin.revPerm.trans p

/-- The permutations of `X` that avoid the pattern `p`. -/
def avoiding {n k : ℕ} (X : Set (Equiv.Perm (Fin n))) (p : Equiv.Perm (Fin k)) :
    Set (Equiv.Perm (Fin n)) :=
  {σ ∈ X | ¬ Contains σ p}

/-- The reverse strategy wins from `X` with Player I to move: after every legal move `p` of
Player I, the reverse pattern of `p` is a legal move in the resulting position, and the reverse
strategy wins again from the position after that reply. This is the least fixed point, which is the
same as winning in the finite game, since every legal move strictly shrinks the finite position. -/
inductive ReverseStrategyWins (n k : ℕ) : Set (Equiv.Perm (Fin n)) → Prop
  | intro (X : Set (Equiv.Perm (Fin n)))
      (hlegal : ∀ p : Equiv.Perm (Fin k), (∃ σ ∈ X, Contains σ p) →
        ∃ σ ∈ avoiding X p, Contains σ (reversePattern p))
      (hrec : ∀ p : Equiv.Perm (Fin k), (∃ σ ∈ X, Contains σ p) →
        ReverseStrategyWins n k (avoiding (avoiding X p) (reversePattern p))) :
      ReverseStrategyWins n k X

/-- **Conjecture 2.9.** For every pattern length $k \ge 3$ and all sufficiently large $n$, the
reverse strategy wins for Player II in the game started from all permutations of length $n$:
whatever pattern Player I chooses, Player II may answer with its reverse. This is stronger than the
statement that the starting position is a $P$-position, since Player II is allowed any winning reply
there. By Proposition 2.7, at $k = 4$ and $n = 5$ the starting position is a $P$-position but the
reverse strategy fails.

Proved and formalized in Lean 4 by Scott Brown
([PALOMAR-2026-12-25-000073](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000073)). -/
@[category research solved, AMS 5 91, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000073"]
theorem reverse_strategy_wins (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀, ∀ n ≥ n₀, ReverseStrategyWins n k Set.univ := by
  sorry

/-- For every pattern length $k \ge 3$, the second player wins the game started from all
permutations of length $n$, for all sufficiently large $n$. The paper gives this as a consequence of
Conjecture 2.9 (`reverse_strategy_wins`).

Proved and formalized in Lean 4 by Scott Brown
([PALOMAR-2026-12-25-000073](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000073)). -/
@[category research solved, AMS 5 91, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000073"]
theorem second_player_wins (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀, ∀ n ≥ n₀, IsPPosition n k Set.univ := by
  sorry

end Arxiv.«2603.16004»
