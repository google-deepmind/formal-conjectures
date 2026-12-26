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
# 1/2-conjectures on the domination game and claw-free graphs

*Reference:* [arXiv:2010.14273](https://arxiv.org/abs/2010.14273)
**1/2-conjectures on the domination game and claw-free graphs**
by *Csilla Bujtás, Vesna Iršič, Sandi Klavžar*
-/

@[expose] public section

namespace Arxiv.«2010.14273»

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The value of the domination game from the position where the vertices in `D` are already
dominated, when it is Dominator's turn if `dominatorTurn` is `true` and Staller's turn otherwise.
A legal move is a vertex whose closed neighbourhood contains a not yet dominated vertex.
Dominator minimises and Staller maximises the number of further moves; the game ends when all
vertices are dominated. The first argument is a bound on the number of remaining moves, which is
never exceeded because every move dominates a new vertex. -/
def gameValue (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → Bool → Finset V → ℕ
  | 0, _, _ => 0
  | k + 1, dominatorTurn, D =>
    if D = Finset.univ then 0 else
      let moves := Finset.univ.filter fun v => ¬ (insert v (G.neighborFinset v) ⊆ D)
      if h : moves.Nonempty then
        1 + (if dominatorTurn then
          moves.inf' h fun v => gameValue G k false (D ∪ insert v (G.neighborFinset v))
        else
          moves.sup' h fun v => gameValue G k true (D ∪ insert v (G.neighborFinset v)))
      else 0

/-- The game domination number $\gamma_g(G)$: the number of moves in the domination game on `G` when
Dominator starts and both players play optimally. -/
def gameDominationNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  gameValue G (Fintype.card V) true ∅

/-- A graph is traceable if it has a Hamiltonian path: an ordering $f(0), f(1), \dots$ of all
vertices in which consecutive vertices are adjacent. -/
def IsTraceable (G : SimpleGraph V) : Prop :=
  ∃ f : Fin (Fintype.card V) ≃ V,
    ∀ (i : Fin (Fintype.card V)) (h : i.val + 1 < Fintype.card V), G.Adj (f i) (f ⟨i.val + 1, h⟩)

/-- **Rall's 1/2-conjecture.** If $G$ is a traceable graph on $n$ vertices, then
$\gamma_g(G) \le \lceil n / 2\rceil$. -/
@[category research open, AMS 5 91]
theorem rall_half_conjecture (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsTraceable G) :
    gameDominationNumber G ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  sorry

/-- **Second 1/2-conjecture** (Conjecture 1.2). If $G$ has minimum degree at least $2$, then
$\gamma_g(G) \le \lceil n / 2\rceil$. -/
@[category research open, AMS 5 91]
theorem half_conjecture_min_degree_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ v, 2 ≤ G.degree v) :
    gameDominationNumber G ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  sorry

end Arxiv.«2010.14273»
