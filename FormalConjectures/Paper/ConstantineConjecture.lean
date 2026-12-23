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
# Constantine's conjecture (2002)

Every proper edge-colouring of $K_{2n}$ with $2n-1$ colours, for $n \ge 3$, admits a
decomposition into $n$ pairwise isomorphic rainbow spanning trees.

This strengthens the Brualdi–Hollingsworth conjecture by requiring the trees to be isomorphic.
The case $n = 2$ fails for $K_4$: under the proper $3$-edge-colouring whose colour classes are the
three perfect matchings, every rainbow spanning tree is a star, and two stars share the edge
joining their centres. Glock, Kühn, Montgomery, and Osthus proved the conjecture for all
sufficiently large $n$. The statement for every $n \ge 3$ remains open.

*References:*
* [Con02] G. M. Constantine, *Multicolored parallelisms of isomorphic spanning trees*,
  Discrete Math. Theor. Comput. Sci. **5** (2002), 121–126.
* [GKMO21] S. Glock, D. Kühn, R. Montgomery, and D. Osthus, *Decompositions into isomorphic rainbow
  spanning trees*, J. Combin. Theory Ser. B **146** (2021), 439–484.
  [arXiv:1903.04262](https://arxiv.org/abs/1903.04262)
-/

@[expose] public section

open SimpleGraph

namespace ConstantineConjecture

/-- `K_{2n}` decomposes into `n` pairwise isomorphic rainbow spanning trees under `c`. -/
def HasIsomorphicRainbowTreeDecomp (n : ℕ)
    (c : (⊤ : SimpleGraph (Fin (2 * n))).EdgeLabeling (Fin (2 * n - 1))) : Prop :=
  ∃ T : Fin n → SimpleGraph (Fin (2 * n)),
    IsRainbowSpanningTreePartition c T ∧ ∀ i j, Nonempty (T i ≃g T j)

/--
**Constantine's conjecture (2002).**

For every $n \ge 3$ and every proper $(2n-1)$-edge-colouring of $K_{2n}$, the edges can be
partitioned into $n$ pairwise isomorphic rainbow spanning trees.
-/
@[category research open, AMS 5]
theorem constantine_conjecture :
    ∀ n : ℕ, 3 ≤ n →
      ∀ c : (⊤ : SimpleGraph (Fin (2 * n))).EdgeLabeling (Fin (2 * n - 1)),
        (⊤ : SimpleGraph (Fin (2 * n))).IsProperEdgeColoring c →
        HasIsomorphicRainbowTreeDecomp n c := by
  sorry

/-- For $n = 1$, every proper colouring of $K_2$ decomposes into one rainbow spanning tree. -/
@[category test, AMS 5]
theorem constantine_one (c : (⊤ : SimpleGraph (Fin (2 * 1))).EdgeLabeling (Fin (2 * 1 - 1)))
    (hc : (⊤ : SimpleGraph (Fin (2 * 1))).IsProperEdgeColoring c) :
    HasIsomorphicRainbowTreeDecomp 1 c := by
  refine ⟨fun _ => starGraph (0 : Fin 2), ⟨fun _ => starGraph_isRainbowSpanningTree_top hc 0, ?_⟩,
    fun _ _ => ⟨Iso.refl⟩⟩
  intro e he
  refine ⟨0, ?_, fun i _ => Subsingleton.elim i 0⟩
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_edgeSet, top_adj] at he
    fin_cases a <;> fin_cases b <;> simp_all [starGraph_adj]

/-- For $n = 2$ ($K_4$), the matching colouring admits no decomposition into two isomorphic rainbow
spanning trees. -/
@[category test, AMS 5]
theorem not_constantine_two :
    ¬ HasIsomorphicRainbowTreeDecomp 2 k4MatchingColoring := by
  sorry

end ConstantineConjecture
