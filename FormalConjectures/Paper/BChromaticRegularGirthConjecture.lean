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
# The b-chromatic conjecture for regular graphs of girth at least five

A *b-coloring* of a graph is a proper vertex coloring such that every color class contains a
vertex (a *b-vertex*) that has a neighbour in every other color class. The *b-chromatic number*
$\varphi(G)$ is the largest number of colors in a b-coloring of $G$. Always
$\varphi(G) \le \Delta(G) + 1$.

El-Sahili and Kouider (2006), and independently Blidia, Maffray and Zemir, conjectured that every
$d$-regular graph of girth at least $5$, other than the Petersen graph, has b-chromatic number
$d + 1$. The Petersen graph is $3$-regular of girth $5$ with b-chromatic number $3$.

*References:*
* [West] D. B. West, *REGS: b-Chromatic Number in Regular Graphs*.
  [dwest.web.illinois.edu](https://dwest.web.illinois.edu/regs/bcolor.html)
* [DFPRZ23] Dettlaff, M., Furmańczyk, H., Peterin, I., Roux, R. and Ziemann, R. (2023).
  "A new approach to b-coloring of regular graphs."
  [arXiv:2311.13283](https://arxiv.org/abs/2311.13283)
-/

@[expose] public section

open SimpleGraph

namespace BChromaticRegularGirthConjecture

/--
A **b-coloring** of `G` with `k` colors is a proper coloring `c` such that every color `i` has
a vertex `v` of color `i` adjacent to vertices of every color other than `i`.
-/
def IsBColoring {V : Type*} (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) : Prop :=
  (∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧
    ∀ i : Fin k, ∃ v : V, c v = i ∧ ∀ j : Fin k, j ≠ i → ∃ w : V, G.Adj v w ∧ c w = j

/--
**The b-chromatic conjecture for regular graphs of girth at least five.**

Every nonempty $d$-regular graph of girth at least $5$ that is not the Petersen graph has a b-coloring
with $d + 1$ colors (equivalently, has b-chromatic number $d + 1$).
-/
@[category research open, AMS 5]
theorem b_chromatic_regular_girth_conjecture :
    ∀ {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      G.IsRegularOfDegree d → 5 ≤ G.egirth → IsEmpty (G ≃g petersenGraph) →
      ∃ c : V → Fin (d + 1), IsBColoring G c := by
  sorry

/-- The constant coloring is a b-coloring of an edgeless graph with one color. -/
@[category test, AMS 5]
theorem isBColoring_bot_one {V : Type*} [Nonempty V] :
    IsBColoring (⊥ : SimpleGraph V) (fun _ => (0 : Fin 1)) := by
  refine ⟨fun u v h => h.elim, fun i => ?_⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨v, Subsingleton.elim _ _, fun j hj => absurd (Subsingleton.elim j i) hj⟩

/-- A b-coloring with $k$ colors uses every color. -/
@[category test, AMS 5]
theorem IsBColoring.surjective {V : Type*} {G : SimpleGraph V} {k : ℕ} {c : V → Fin k}
    (hc : IsBColoring G c) : Function.Surjective c :=
  fun i => let ⟨v, hv, _⟩ := hc.2 i; ⟨v, hv⟩

end BChromaticRegularGirthConjecture
