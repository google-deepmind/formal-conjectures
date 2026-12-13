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
# Erdős Problem 584

*References:*
- [erdosproblems.com/584](https://www.erdosproblems.com/584)
- [DuEr82] Duke, Richard and Erdős, Paul, *Subgraphs in which each pair of edges lies in a
  short common cycle*. Congr. Numer. 35 (1982), 253-260.
- [DER84] Duke, Richard, Erdős, Paul, and Rödl, Vojtěch, *More results on subgraphs with many
  short cycles*. Congr. Numer. 43 (1984), 295-300.
- [FoSu08b] Fox, Jacob and Sudakov, Benny, *On a problem of Duke-Erdős-Rödl on cycle-connected
  subgraphs*. J. Combin. Theory Ser. B (2008), 1056-1062.
-/

@[expose] public section

namespace Erdos584

open Filter SimpleGraph

variable {V : Type*}

/-- Every two distinct edges lie on a common cycle of length at most six in `H`, and
edges sharing a vertex lie on a common four-cycle in `H`. -/
def IsStronglySixCycleConnected (H : SimpleGraph V) : Prop :=
  ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f →
    (∃ C : Cycle H, e ∈ C.edges ∧ f ∈ C.edges ∧ C.length ≤ 6) ∧
    (edgesAdjacent e f →
      ∃ C : Cycle H, e ∈ C.edges ∧ f ∈ C.edges ∧ C.length = 4)

open scoped Classical in
/--
For all sufficiently small $\beta > 0$, does every sufficiently large graph with at least
$n^{2-\beta}$ edges contain a subgraph with $\gg n^{2-3\beta}$ edges in which each pair of
edges lies on a cycle of length at most six and each adjacent pair lies on a four-cycle?
The cycles are contained in the subgraph; the implicit constant may depend on $\beta$.
See [DER84, Sections 1 and 3](https://users.renyi.hu/~p_erdos/1984-09.pdf).
-/
@[category research open, AMS 5, question]
theorem erdos_584.parts.i :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β < β₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        ∀ G : SimpleGraph (Fin n), (n : ℝ) ^ (2 - β) ≤ (G.edgeFinset.card : ℝ) →
          ∃ H : SimpleGraph (Fin n), H ≤ G ∧
            c * (n : ℝ) ^ (2 - 3 * β) ≤ (H.edgeFinset.card : ℝ) ∧
            IsStronglySixCycleConnected H := by
  sorry

end Erdos584
