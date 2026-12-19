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
# Monotonicity of the graph coloring game

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Graph_coloring_game)
* [Zh99] Zhu, X. (1999). "The game coloring number of planar graphs." *J. Combin. Theory Ser. B*
  75, pp. 245--258. [doi:10.1006/jctb.1998.1878](https://doi.org/10.1006/jctb.1998.1878)
-/

@[expose] public section

open SimpleGraph

namespace GraphColoringGame

/-- The two players of the vertex coloring game. -/
inductive Player
  | alice
  | bob
  deriving DecidableEq

variable {V : Type*} [DecidableEq V]

/-- In the partial coloring `f`, where `none` marks an uncolored vertex, coloring the uncolored
vertex `v` with the color `c` is a legal move: no neighbor of `v` has the color `c`. -/
def Legal (G : SimpleGraph V) (k : ℕ) (f : V → Option (Fin k)) (v : V) (c : Fin k) : Prop :=
  f v = none ∧ ∀ w, G.Adj v w → f w ≠ some c

/-- In the vertex coloring game on `G` with `k` colors, Alice has a winning strategy from the
partial coloring `f` with `t` to move. The players alternately make legal moves. The game ends
when the player to move has no legal move. Alice wins if every vertex is then colored, and Bob
wins otherwise. -/
inductive AliceWins (G : SimpleGraph V) (k : ℕ) : Player → (V → Option (Fin k)) → Prop
  /-- Every vertex is colored: the game is over and Alice has won. -/
  | done {t : Player} {f : V → Option (Fin k)} : (∀ v, f v ≠ none) → AliceWins G k t f
  /-- Alice has a legal move after which she wins. -/
  | alice {f : V → Option (Fin k)} (v : V) (c : Fin k) :
      Legal G k f v c → AliceWins G k .bob (Function.update f v (some c)) →
      AliceWins G k .alice f
  /-- Bob has a legal move, and Alice wins after each of his legal moves. -/
  | bob {f : V → Option (Fin k)} :
      (∃ v c, Legal G k f v c) →
      (∀ v c, Legal G k f v c → AliceWins G k .alice (Function.update f v (some c))) →
      AliceWins G k .bob f

/-- Alice wins the vertex coloring game on `G` with `k` colors: she has a winning strategy when
she moves first on the uncolored graph. -/
def AliceWinsGame (G : SimpleGraph V) (k : ℕ) : Prop :=
  AliceWins G k .alice fun _ => none

/--
**Monotonicity of the graph coloring game.**

Suppose Alice has a winning strategy for the vertex coloring game on a finite graph $G$ with $k$
colors. Does she have one with $k + 1$ colors? Zhu [Zh99] asked this question.
-/
@[category research open, question, AMS 5 91]
theorem graph_coloring_game_monotone :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
      AliceWinsGame G k → AliceWinsGame G (k + 1) := by
  sorry

/-- With no colors, Alice loses on every nonempty graph. -/
@[category test, AMS 5 91]
theorem not_aliceWinsGame_zero [Nonempty V] (G : SimpleGraph V) : ¬ AliceWinsGame G 0 := by
  intro h
  cases h with
  | done hf => exact hf (Classical.arbitrary V) rfl
  | alice _ c _ _ => exact c.elim0

/-- With one color, Alice wins on a graph with one vertex. -/
@[category test, AMS 5 91]
theorem aliceWinsGame_unique [Unique V] (G : SimpleGraph V) : AliceWinsGame G 1 :=
  .alice default 0 ⟨rfl, by simp⟩ (.done fun v => by simp [Unique.eq_default v])

end GraphColoringGame
