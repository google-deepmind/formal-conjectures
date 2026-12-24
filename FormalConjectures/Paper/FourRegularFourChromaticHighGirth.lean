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
# $4$-regular $4$-chromatic graphs of arbitrarily high girth

Grünbaum conjectured that for all $k$ and $m$ there exist $m$-regular $k$-chromatic graphs of
arbitrarily large girth. This is false in general: Johansson proved that triangle-free graphs of
maximum degree $\Delta$ have chromatic number $O(\Delta / \log \Delta)$. Some small cases remain
open, among them the question of whether there exist $4$-regular $4$-chromatic graphs of
arbitrarily high girth. Only a few $4$-regular $4$-chromatic graphs of girth at least $4$ are
known, such as the Chvátal graph, the Brinkmann graph and the Grünbaum graph.

*References:*
* [Open Problem Garden] *$4$-regular $4$-chromatic graphs of high girth*.
  [openproblemgarden.org](https://www.openproblemgarden.org/op/high_girth_low_degree_4_chromatic_graphs)
-/

@[expose] public section

open SimpleGraph

namespace FourRegularFourChromaticHighGirth

/--
**Are there $4$-regular $4$-chromatic graphs of arbitrarily high girth?**

For every $g$ there is a finite $4$-regular graph of girth at least $g$ with chromatic number at
least $4$.
-/
@[category research open, AMS 5]
theorem four_regular_four_chromatic_high_girth :
    ∀ g : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 4 ∧ g ≤ G.girth ∧ 4 ≤ G.chromaticNumber := by
  sorry


/-- The complete graph $K_5$ is $4$-regular. -/
@[category test, AMS 5]
theorem completeGraph_five_isRegularOfDegree : (⊤ : SimpleGraph (Fin 5)).IsRegularOfDegree 4 := by
  intro v
  revert v
  decide

/-- The complete graph $K_5$ has chromatic number $5$, hence at least $4$. -/
@[category test, AMS 5]
theorem completeGraph_five_chromaticNumber :
    4 ≤ (⊤ : SimpleGraph (Fin 5)).chromaticNumber := by
  rw [chromaticNumber_top]
  simp
  norm_num


end FourRegularFourChromaticHighGirth
