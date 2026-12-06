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
# The graph colouring game

In the vertex colouring game on a graph $G$ with $k$ colours, Alice and Bob take turns, and Alice
moves first. A move colours one uncoloured vertex with one of the $k$ colours, so that no
neighbour already has that colour. Alice wins if the whole graph gets coloured. Bob wins if the
game stops earlier, that is, if some uncoloured vertex has no legal colour left.

The *game chromatic number* $\chi_g(G)$ is the least $k$ for which Alice has a winning strategy.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Graph_coloring_game)
- [Bo91] Bodlaender, H. L., *On the complexity of some coloring games*. Graph-Theoretic Concepts
  in Computer Science, Lecture Notes in Comput. Sci. 484 (1991), 30-40.
- [FKKT93] Faigle, U., Kern, W., Kierstead, H. A. and Trotter, W. T., *On the game chromatic
  number of some classes of graphs*. Ars Combin. 35 (1993), 143-150.
- [Pe07] Peterin, I., *Game chromatic number of Cartesian product graphs*. Electron. Notes Discrete
  Math. 29 (2007), 353-357.
-/

@[expose] public section

open SimpleGraph

namespace GraphColoringGame

variable {V : Type*} [DecidableEq V]

/-- In the partial colouring `c`, the vertex `v` is uncoloured and may receive the colour `i`:
no neighbour of `v` has colour `i`. -/
def IsLegal (G : SimpleGraph V) (k : ℕ) (c : V → Option (Fin k)) (v : V) (i : Fin k) : Prop :=
  c v = none ∧ ∀ w, G.Adj v w → c w ≠ some i

/-- `AliceWins G k c b` says that Alice can force a win from the partial colouring `c`, where `b`
is `true` if Alice moves next. Alice wins once every vertex is coloured. On her turn she needs one
legal move that keeps a winning position. On Bob's turn, Bob must have a legal move, and every
legal move must keep a winning position for Alice. -/
inductive AliceWins (G : SimpleGraph V) (k : ℕ) : (V → Option (Fin k)) → Bool → Prop
  | done (c : V → Option (Fin k)) (b : Bool) : (∀ v, (c v).isSome) → AliceWins G k c b
  | alice (c : V → Option (Fin k)) (v : V) (i : Fin k) : IsLegal G k c v i →
      AliceWins G k (Function.update c v (some i)) false → AliceWins G k c true
  | bob (c : V → Option (Fin k)) : (∃ v i, IsLegal G k c v i) →
      (∀ v i, IsLegal G k c v i → AliceWins G k (Function.update c v (some i)) true) →
      AliceWins G k c false

/-- Alice has a winning strategy for the colouring game on `G` with `k` colours, starting from the
empty colouring with Alice to move. -/
def AliceWinsGame (G : SimpleGraph V) (k : ℕ) : Prop :=
  AliceWins G k (fun _ ↦ none) true

/-- The game chromatic number $\chi_g(G)$: the least number of colours for which Alice has a
winning strategy. For a finite graph, Alice wins with $\Delta(G) + 1$ colours, so the set is
nonempty. -/
noncomputable def gameChromaticNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | AliceWinsGame G k}

/-- Sanity check: Alice wins on a single vertex with one colour. -/
@[category test, AMS 5 91]
theorem aliceWinsGame_bot_fin_one : AliceWinsGame (⊥ : SimpleGraph (Fin 1)) 1 :=
  .alice _ 0 0 ⟨rfl, by simp⟩ (.done _ _ fun v ↦ by fin_cases v; simp)

/-- Sanity check: Alice cannot win on a single vertex with no colours. -/
@[category test, AMS 5 91]
theorem not_aliceWinsGame_bot_fin_one_zero : ¬ AliceWinsGame (⊥ : SimpleGraph (Fin 1)) 0 := by
  intro h
  cases h with
  | done _ _ h => simpa using h 0
  | alice _ _ i _ _ => exact i.elim0

/--
Suppose Alice has a winning strategy for the vertex colouring game on a graph $G$ with $k$
colours. Does she have one with $k + 1$ colours?
-/
@[category research open, question, AMS 5 91]
theorem more_colors :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ), AliceWinsGame G k → AliceWinsGame G (k + 1) := by
  sorry

/--
Is $\chi_g(Q_n) = n + 1$ for every hypercube $Q_n$?
-/
@[category research open, question, AMS 5 91]
theorem hypercube_game_chromatic :
    ∀ n : ℕ, gameChromaticNumber (SimpleGraph.hypercube n) = n + 1 := by
  sorry

/--
$\chi_g(Q_n) = n + 1$ is known for $n \leq 4$ [Pe07].
-/
@[category research solved, AMS 5 91]
theorem hypercube_game_chromatic.variants.le_four (n : ℕ) (hn : n ≤ 4) :
    gameChromaticNumber (SimpleGraph.hypercube n) = n + 1 := by
  sorry

/--
Every finite forest has game chromatic number at most $4$, and some forest needs $4$ colours
[FKKT93].
-/
@[category research solved, AMS 5 91]
theorem forests :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsAcyclic → gameChromaticNumber G ≤ 4) ∧
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsAcyclic ∧ gameChromaticNumber G = 4 := by
  sorry

end GraphColoringGame
