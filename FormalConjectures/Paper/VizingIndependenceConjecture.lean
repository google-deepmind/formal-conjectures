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
# Vizing's independence number conjecture (1965)

*References:*
* [Vi65] Vizing, V. G. (1965). "Critical graphs with given chromatic class."
  *Diskret. Analiz* 5, pp. 9--17.
* [Vi68] Vizing, V. G. (1968). "Some unsolved problems in graph theory."
  *Russian Math. Surveys* 23, pp. 125--141.
* [St19] Steffen, E. (2019). "Approximating Vizing's independence number conjecture."
  *Australas. J. Combin.* 75, pp. 265--271.
  [arXiv:1609.00808](https://arxiv.org/abs/1609.00808)
-/

@[expose] public section

open SimpleGraph Finset

namespace VizingIndependenceConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/--
**Vizing's independence number conjecture (1965).**

Every edge-chromatic critical finite simple graph $G$ on $n$ vertices has independence number
at most $n / 2$, i.e., $2 \alpha(G) \le |V(G)|$.

*References:* [Vi65], [Vi68], [St19].
-/
@[category research open, AMS 5]
theorem vizing_independence_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsEdgeChromaticCritical → 2 * G.indepNum ≤ Fintype.card V := by
  sorry

omit [DecidableEq V] in
/-- For any complete graph on at least two vertices, `α(Kₙ) = 1`, so `2 * α(Kₙ) ≤ n`. -/
@[category test, AMS 5]
theorem two_mul_indepNum_le_card_completeGraph (hcard : 2 ≤ Fintype.card V) :
    2 * (⊤ : SimpleGraph V).indepNum ≤ Fintype.card V := by
  have hindep : (⊤ : SimpleGraph V).indepNum ≤ 1 := by
    obtain ⟨s, hs⟩ := (⊤ : SimpleGraph V).exists_isNIndepSet_indepNum
    rw [← hs.2]
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    by_contra hab
    exact hs.1 ha hb hab hab
  omega

/-- Vizing's independence number conjecture holds for `K₃`. -/
@[category test, AMS 5]
theorem vizing_independence_completeGraph_fin_three :
    2 * (⊤ : SimpleGraph (Fin 3)).indepNum ≤ Fintype.card (Fin 3) :=
  two_mul_indepNum_le_card_completeGraph (by decide)

end VizingIndependenceConjecture
