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
# Tarsi's conjecture on the union of a forest and a 2-degenerate graph

A graph is $k$-degenerate if every nonempty subgraph has a vertex of degree at most $k$. Tarsi
conjectured that the union of a forest and a $2$-degenerate graph is $5$-colourable. Six colours
suffice, by taking the product of a $2$-colouring and a $3$-colouring. The bound $5$ is best
possible, since $K_5$ is such a union. Klein and Schönheim [KS93, KS95] generalised the conjecture
to unions of any finite number of degenerate graphs. Klein [Kl94] and Klein and Schönheim [KS95]
obtained partial results. Tarsi's conjecture is described as open in [Bi24, p. 27] and
[PA24, p. 205].

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/coloring_the_union_of_degenerate_graphs)
* [Kl94] Klein, R. (1994). "On the colorability of $m$-composed graphs." *Discrete Math.* 133,
  pp. 181--190. [doi:10.1016/0012-365X(94)90025-6](https://doi.org/10.1016/0012-365X(94)90025-6)
* [KS93] Klein, R. and Schönheim, J. (1993). "Decomposition of $K_n$ into degenerate graphs."
  In *Combinatorics and Graph Theory* (Hefei, 1992), World Scientific, pp. 141--155.
* [KS95] Klein, R. and Schönheim, J. (1995). "On the colorability of graphs decomposable into
  degenerate graphs with specified degeneracy." *Australas. J. Combin.* 12, pp. 201--208.
  [PDF](https://ajc.maths.uq.edu.au/pdf/12/ocr-ajc-v12-p201.pdf)
* [Bi24] Bickle, A. (2024). "A survey of maximal $k$-degenerate graphs and $k$-trees."
  *Theory Appl. Graphs*, pp. 1--73.
  [doi:10.20429/tag.2024.000105](https://doi.org/10.20429/tag.2024.000105)
* [PA24] Picasarri-Arrieta, L. (2024). "Digraph colouring." PhD thesis, Université Côte d'Azur.
  [tel-04633967](https://theses.hal.science/tel-04633967)
-/

@[expose] public section

open SimpleGraph

namespace TarsiDegenerateUnion

/--
**Tarsi's conjecture.** The union of a $1$-degenerate graph (a forest) and a $2$-degenerate graph
on the same finite vertex set is $5$-colourable.
-/
@[category research open, AMS 5]
theorem tarsi_degenerate_union (V : Type) [Fintype V] (G₁ G₂ : SimpleGraph V)
    (h₁ : G₁.IsDegenerate 1) (h₂ : G₂.IsDegenerate 2) : (G₁ ⊔ G₂).Colorable 5 := by
  sorry

/--
**The Klein–Schönheim conjecture** [KS95]. If $G_i$ is $m_i$-degenerate for $1 \le i \le s$, then
the union of $G_1, \dots, G_s$ is colourable with
$$\sum_i m_i + \left\lfloor \tfrac12\Bigl(1 + \sqrt{1 + 8 \sum_{i<j} m_i m_j}\Bigr)\right\rfloor$$
colours. The integer square root `Nat.sqrt` gives the same floor.
-/
@[category research open, AMS 5]
theorem tarsi_degenerate_union.variants.klein_schonheim (V : Type) [Fintype V] (s : ℕ)
    (m : Fin s → ℕ) (G : Fin s → SimpleGraph V) (hG : ∀ i, (G i).IsDegenerate (m i)) :
    (⨆ i, G i).Colorable
      (∑ i, m i + (1 + Nat.sqrt (1 + 8 * ∑ j, ∑ i with i < j, m i * m j)) / 2) := by
  sorry

/-- For a forest and a $2$-degenerate graph, the Klein–Schönheim bound is $5$. -/
@[category test, AMS 5]
theorem klein_schonheim_bound_one_two :
    ∑ i, ![1, 2] i + (1 + Nat.sqrt (1 + 8 * ∑ j, ∑ i with i < j, ![1, 2] i * ![1, 2] j)) / 2
      = 5 := by
  decide +kernel

/-- For one $m$-degenerate graph, the Klein–Schönheim bound is the greedy bound $m + 1$. -/
@[category test, AMS 5]
theorem klein_schonheim_bound_single (m : ℕ) :
    ∑ i, ![m] i + (1 + Nat.sqrt (1 + 8 * ∑ j, ∑ i with i < j, ![m] i * ![m] j)) / 2
      = m + 1 := by
  simp

/-- A degenerate graph on a finite vertex set can be checked by a decidable condition. -/
@[category API, AMS 5]
theorem isDegenerate_iff_filter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    G.IsDegenerate r ↔ ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, (s.filter (G.Adj v)).card ≤ r := by
  simp only [SimpleGraph.IsDegenerate, SimpleGraph.neighborsWithin]
  congr! 7
  convert rfl

/-- The complete graph $K_5$ is the union of a path, which is $1$-degenerate, and its complement,
which is $2$-degenerate. So the bound $5$ in Tarsi's conjecture is best possible. -/
@[category test, AMS 5]
theorem exists_union_not_colorable_four :
    ∃ G₁ G₂ : SimpleGraph (Fin 5), G₁.IsDegenerate 1 ∧ G₂.IsDegenerate 2 ∧
      ¬ (G₁ ⊔ G₂).Colorable 4 := by
  refine ⟨fromRel fun i j => (i : ℕ) + 1 = j, (fromRel fun i j => (i : ℕ) + 1 = j)ᶜ, ?_, ?_, ?_⟩
  · rw [isDegenerate_iff_filter]
    decide +kernel
  · rw [isDegenerate_iff_filter]
    decide +kernel
  · rw [sup_compl_eq_top]
    intro h
    have := h.card_le_of_pairwise_adj (f := id) (fun i j hij => hij)
    simp at this

end TarsiDegenerateUnion
