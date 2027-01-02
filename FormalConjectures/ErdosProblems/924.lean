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
# Erdős Problem 924

*References:*
- [erdosproblems.com/924](https://www.erdosproblems.com/924)
- [ErHa67] Erdős, P. and Hajnal, A., *Research Problem 2.5*. J. Comb. Theory (1967).
- [Er69b] Erdős, P., *Problems and results in chromatic graph theory*. Proof Techniques in Graph
  Theory (Proc. Second Ann Arbor Graph Theory Conf., Ann Arbor, Mich., 1968) (1969), 27-35.
- [Er75b] Erdős, Paul, *Problems and results in combinatorial number theory*. Journées Arithmétiques
  de Bordeaux (Conf., Univ. Bordeaux, Bordeaux, 1974) (1975), 295-310.
- [Fo70] Folkman, Jon, *Graphs with monochromatic complete subgraphs in every edge coloring*.
  SIAM J. Appl. Math. (1970), 19-24.
- [NeRo76] Nešetřil, Jaroslav and Rödl, Vojtěch, *The Ramsey property for graphs with forbidden
  complete subgraphs*. J. Combinatorial Theory Ser. B (1976), 243-249.
-/

@[expose] public section

open SimpleGraph

namespace Erdos924

/--
A simple graph `G` is *edge-Ramsey for `K_l` with `k` colours* (in arrow notation,
$G \to (K_l)_k^e$) if every `k`-colouring of its edges contains a monochromatic `l`-clique.
-/
def IsEdgeRamseyFor {V : Type*} (G : SimpleGraph V) (k l : ℕ) : Prop :=
  ∀ c : G.edgeSet → Fin k, ∃ (i : Fin k) (s : Finset V),
    G.IsNClique l s ∧
    ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → ∀ (h : G.Adj u v), c ⟨s(u, v), h⟩ = i

/--
Let $k \ge 2$ and $l \ge 3$. Is there a graph $G$ which contains no $K_{l+1}$ such that every
$k$-colouring of the edges of $G$ contains a monochromatic copy of $K_l$?

A question of Erdős and Hajnal [ErHa67]. Folkman [Fo70] proved this when $k = 2$, and the general
case was proved by Nešetřil and Rödl [NeRo76]. See also Problem 582 for the special case
$k = 2, l = 3$.
-/
@[category research solved, question, AMS 5]
theorem erdos_924 :
    ∀ k ≥ 2, ∀ l ≥ 3, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.CliqueFree (l + 1) ∧ IsEdgeRamseyFor G k l := by
  sorry

/--
Folkman [Fo70] proved the $k = 2$ case of Erdős Problem 924: for every $l \ge 3$, there exists a
finite $K_{l+1}$-free graph such that every $2$-colouring of its edges contains a monochromatic
$K_l$.
-/
@[category research solved, AMS 5]
theorem erdos_924.variants.folkman :
    ∀ l ≥ 3, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.CliqueFree (l + 1) ∧ IsEdgeRamseyFor G 2 l := by
  sorry

/--
Sanity check for the degenerate case $l = 2$: a single edge $K_2$ is triangle-free
(`CliqueFree 3`) and every `k`-colouring of its edges ($k \ge 1$) trivially contains a
monochromatic $K_2$.
-/
@[category test, AMS 5]
theorem erdos_924.test.l_eq_2 :
    ∀ k ≥ 1, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.CliqueFree 3 ∧ IsEdgeRamseyFor G k 2 := by
  intro k _
  refine ⟨2, ⊤, cliqueFree_of_card_lt (by simp), fun c ↦ ?_⟩
  refine ⟨c ⟨s((0 : Fin 2), (1 : Fin 2)), by decide⟩, Finset.univ, ⟨by simp, by simp⟩,
    fun u _ v _ huv ↦ ?_⟩
  have hpair : s(u, v) = s((0 : Fin 2), (1 : Fin 2)) := by
    fin_cases u <;> fin_cases v
    · exact (huv rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (huv rfl).elim
  exact congrArg c (Subtype.ext hpair)

/--
Sanity check confirming `IsEdgeRamseyFor` agrees with Mathlib's `SimpleGraph.EdgeLabeling`:
every `k`-edge-colouring contains a monochromatic `l`-clique iff some colour class `labelGraph i`
is not `l`-clique-free.
-/
@[category test, AMS 5]
theorem erdos_924.test.iff_labelGraph {V : Type*} (G : SimpleGraph V) (k l : ℕ) :
    IsEdgeRamseyFor G k l ↔
      ∀ c : G.EdgeLabeling (Fin k), ∃ i : Fin k, ¬ (c.labelGraph i).CliqueFree l := by
  constructor
  · intro h c
    obtain ⟨i, s, hs, hmono⟩ := h c
    refine ⟨i, fun hfree ↦ hfree s ⟨?_, hs.card_eq⟩⟩
    intro u hu v hv huv
    rw [EdgeLabeling.labelGraph_adj]
    exact ⟨hs.isClique hu hv huv, hmono hu hv (hs.isClique hu hv huv)⟩
  · intro h c
    obtain ⟨i, hi⟩ := h c
    obtain ⟨s, hs⟩ := Classical.not_forall.mp hi
    have hs' : (EdgeLabeling.labelGraph c i).IsNClique l s := Classical.not_not.mp hs
    refine ⟨i, s, ⟨?_, hs'.card_eq⟩, fun u hu v hv huv ↦ ?_⟩
    · intro u hu v hv hne
      exact ((EdgeLabeling.labelGraph_adj u v).mp (hs'.isClique hu hv hne)).1
    · exact ((EdgeLabeling.labelGraph_adj u v).mp (hs'.isClique hu hv huv.ne)).2

end Erdos924
