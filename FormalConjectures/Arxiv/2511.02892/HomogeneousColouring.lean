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
# Homogeneous colourings of cubic graphs

A *$k$-homogeneous colouring* of a graph is a proper vertex colouring in which exactly $k$ colours
appear in the open neighbourhood of every vertex. A graph without isolated vertices has a
$1$-homogeneous colouring if and only if it is bipartite. Every bipartite cubic graph has a
$2$-homogeneous colouring with at most $4$ colours (Hao, Liu and Romaniello), while some cubic
graphs have no $2$-homogeneous colouring.

*References:*
- B. Lužar and R. Soták, *Homogeneous coloring of cubic graphs*, Problems 5.1 and 5.2 in
  A. Onderko (ed.), *Open problems of the 33rd Workshop on Cycles and Colourings*,
  [arXiv:2511.02892](https://arxiv.org/abs/2511.02892) (2025).
- M. Janicová, T. Madaras, R. Soták and B. Lužar, *From NMNR-coloring of hypergraphs to
  homogenous coloring of graphs*, Ars Mathematica Contemporanea 12 (2) (2017), 351–360.
- R.-X. Hao, J. Liu and F. Romaniello, *On 2-homogeneous colourings of cubic bipartite graphs*,
  [arXiv:2611.16649](https://arxiv.org/abs/2611.16649) (2026).
-/

@[expose] public section

namespace Arxiv.«2511.02892»

open SimpleGraph

variable {V α : Type*} [Fintype V] [DecidableEq α]

/-- The map `c` is a *`k`-homogeneous colouring* of `G` if it is a proper colouring and exactly
`k` colours appear in the open neighbourhood of every vertex. -/
def IsHomogeneousColoring (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (c : V → α) : Prop :=
  (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ v, ((G.neighborFinset v).image c).card = k

instance (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (c : V → α) [DecidableEq V] :
    Decidable (IsHomogeneousColoring G k c) := by
  unfold IsHomogeneousColoring; infer_instance

/-- If a cubic graph has a $2$-homogeneous colouring, then it has one with at most $4$ colours.
([Problem 5.1](https://arxiv.org/pdf/2511.02892#page=6))

A colouring with any number of colours can be relabelled to take values in `ℕ`. The bipartite
case is proved in arXiv:2611.16649. -/
@[category research open, AMS 5]
theorem homogeneous_colouring_four :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 →
      (∃ c : V → ℕ, IsHomogeneousColoring G 2 c) →
      ∃ c : V → Fin 4, IsHomogeneousColoring G 2 c := by
  sorry

/-- There are only finitely many connected bridgeless cubic graphs without a $2$-homogeneous
colouring. ([Problem 5.2](https://arxiv.org/pdf/2511.02892#page=6))

There are finitely many such graphs up to isomorphism if and only if their orders are bounded.
We state the bound on the order. -/
@[category research open, AMS 5]
theorem homogeneous_colouring_bridgeless :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N < Fintype.card V → G.Connected → G.IsRegularOfDegree 3 →
      (∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v)) →
      ∃ c : V → ℕ, IsHomogeneousColoring G 2 c := by
  sorry

/-- The complete graph $K_4$ is cubic and has no $2$-homogeneous colouring: a proper colouring
uses $4$ distinct colours, so every neighbourhood sees $3$ colours. -/
@[category test, AMS 5]
theorem not_isHomogeneousColoring_completeGraph_four (c : Fin 4 → ℕ) :
    ¬ IsHomogeneousColoring (⊤ : SimpleGraph (Fin 4)) 2 c := by
  rintro ⟨hc, h⟩
  have hinj : Set.InjOn c ((⊤ : SimpleGraph (Fin 4)).neighborFinset 0 : Set (Fin 4)) :=
    fun u _ v _ huv => by_contra fun hne => hc u v hne huv
  have := h 0
  rw [Finset.card_image_of_injOn hinj] at this
  exact absurd this (by decide)

local instance : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj := fun u v => by
  unfold completeBipartiteGraph; infer_instance

/-- The complete bipartite graph $K_{3,3}$ is cubic. -/
@[category test, AMS 5]
theorem completeBipartiteGraph_three_isRegularOfDegree :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3 := by
  unfold IsRegularOfDegree; decide

/-- The complete bipartite graph $K_{3,3}$ has a $2$-homogeneous colouring with $4$ colours:
colour each side with two colours, one of them used once. -/
@[category test, AMS 5]
theorem isHomogeneousColoring_completeBipartiteGraph_three :
    IsHomogeneousColoring (completeBipartiteGraph (Fin 3) (Fin 3)) 2
      (Sum.elim (fun i => if i = 0 then (0 : Fin 4) else 1)
        (fun j => if j = 0 then 2 else 3)) := by
  decide

end Arxiv.«2511.02892»
