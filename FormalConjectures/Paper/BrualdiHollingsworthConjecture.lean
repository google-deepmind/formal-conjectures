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
# The Brualdi–Hollingsworth conjecture

Glock, Kühn, Montgomery, and Osthus [GKMO21] proved that the conjecture holds for all sufficiently
large orders $m$; the all-orders statement ($m \ge 3$) remains open.

*References:*
- [BH96] R. A. Brualdi and S. Hollingsworth, *Multicolored trees in complete graphs*,
  J. Combin. Theory Ser. B **68** (1996), no. 2, 310–313.
  [doi:10.1006/jctb.1996.0071](https://doi.org/10.1006/jctb.1996.0071)
- [KMV00] J. Krussel, S. Marshall, and H. Verrall, *Spanning trees orthogonal to
  one-factorizations of $K_{2n}$*, Ars Combin. **57** (2000), 77–82.
- [PS18] A. Pokrovskiy and B. Sudakov, *Linearly many rainbow trees in properly edge-coloured
  complete graphs*, J. Combin. Theory Ser. B **132** (2018), 134–156.
  [doi:10.1016/j.jctb.2018.03.005](https://doi.org/10.1016/j.jctb.2018.03.005)
- [GKMO21] S. Glock, D. Kühn, R. Montgomery, and D. Osthus, *Decompositions into isomorphic rainbow
  spanning trees*, J. Combin. Theory Ser. B **146** (2021), 439–484.
  [arXiv:1903.04262](https://arxiv.org/abs/1903.04262)
-/

@[expose] public section

open SimpleGraph

namespace BrualdiHollingsworthConjecture

/--
**The Brualdi–Hollingsworth conjecture (1996).**

For every integer $m \ge 3$, in any proper $(2m - 1)$-edge-coloring (equivalently, any
1-factorization) of the complete graph $K_{2m}$, the edge set of $K_{2m}$ can be partitioned
into $m$ edge-disjoint rainbow spanning trees.

*Reference:* [BH96].
-/
@[category research open, AMS 5]
theorem brualdi_hollingsworth_conjecture :
    ∀ m : ℕ, 3 ≤ m →
      ∀ c : (⊤ : SimpleGraph (Fin (2 * m))).EdgeLabeling (Fin (2 * m - 1)),
        (⊤ : SimpleGraph (Fin (2 * m))).IsProperEdgeColoring c →
        ∃ T : Fin m → SimpleGraph (Fin (2 * m)),
          IsRainbowSpanningTreePartition c T := by
  sorry

/--
**Brualdi–Hollingsworth (1996) partial result:** For every $m \ge 3$, any proper
$(2m - 1)$-edge-coloring of $K_{2m}$ contains at least two edge-disjoint rainbow spanning trees.

*Reference:* [BH96, Theorem 2].
-/
@[category research solved, AMS 5]
theorem brualdi_hollingsworth_conjecture.variants.two_disjoint :
    ∀ m : ℕ, 3 ≤ m →
      ∀ c : (⊤ : SimpleGraph (Fin (2 * m))).EdgeLabeling (Fin (2 * m - 1)),
        (⊤ : SimpleGraph (Fin (2 * m))).IsProperEdgeColoring c →
        ∃ T₁ T₂ : SimpleGraph (Fin (2 * m)),
          IsRainbowSpanningTree c T₁ ∧ IsRainbowSpanningTree c T₂ ∧
          Disjoint T₁.edgeSet T₂.edgeSet := by
  sorry

/--
For $m = 1$ ($K_2$), every proper $1$-edge-coloring admits a trivial rainbow spanning tree
partition consisting of $K_2$ itself.
-/
@[category test, AMS 5]
theorem exists_rainbowSpanningTreePartition_one
    (c : (⊤ : SimpleGraph (Fin (2 * 1))).EdgeLabeling (Fin (2 * 1 - 1)))
    (hc : (⊤ : SimpleGraph (Fin (2 * 1))).IsProperEdgeColoring c) :
    ∃ T : Fin 1 → SimpleGraph (Fin 2), IsRainbowSpanningTreePartition c T := by
  refine ⟨fun _ => starGraph (0 : Fin 2), fun _ => starGraph_isRainbowSpanningTree_top hc 0, ?_⟩
  intro e he
  refine ⟨0, ?_, fun i _ => Subsingleton.elim i 0⟩
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_edgeSet, top_adj] at he
    fin_cases a <;> fin_cases b <;> simp_all [starGraph_adj]

/--
For $m = 2$ ($K_4$), the matching colouring admits no rainbow spanning tree partition into two
trees.
-/
@[category test, AMS 5]
theorem not_exists_rainbowSpanningTreePartition_two :
    ¬ ∃ T : Fin 2 → SimpleGraph (Fin 4),
      IsRainbowSpanningTreePartition k4MatchingColoring T := by
  rintro ⟨T, hT, hpart⟩
  refine not_exists_disjoint_rainbowSpanningTree_k4MatchingColoring ⟨T 0, T 1, hT 0, hT 1, ?_⟩
  rw [Set.disjoint_left]
  intro e he0 he1
  obtain ⟨i, -, huniq⟩ := hpart e (edgeSet_mono (hT 0).1 he0)
  exact absurd ((huniq 0 he0).trans (huniq 1 he1).symm) (by decide)

end BrualdiHollingsworthConjecture
