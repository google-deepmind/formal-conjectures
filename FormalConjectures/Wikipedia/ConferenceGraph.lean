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
# Existence of conference graphs

A conference graph is a strongly regular graph with parameters $v$, $k = (v-1)/2$,
$\lambda = (v-5)/4$ and $\mu = (v-1)/4$. If one exists, then $v \equiv 1 \pmod 4$ and $v$ is a
sum of two squares [BCN89]. The Paley graphs are conference graphs on $q$ vertices for every prime
power $q \equiv 1 \pmod 4$. It is open whether a conference graph exists for every $v > 1$ that
satisfies the necessary conditions. A conference graph on $85$ vertices was constructed in 2026
[Ve26].

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Conference_graph)
- [BCN89] Brouwer, A. E., Cohen, A. M. and Neumaier, A., *Distance-Regular Graphs*.
  Springer-Verlag, Berlin, 1989.
- [BV22] Brouwer, A. E. and Van Maldeghem, H., *Strongly Regular Graphs*, Section 8.2.
  Cambridge University Press, 2022.
- [Ve26] Verma, H., *A symmetric conference matrix of order 86*.
  [arXiv:2610.08893](https://arxiv.org/abs/2610.08893) (2026).
-/

@[expose] public section

open SimpleGraph

namespace ConferenceGraph

/-- A graph on `Fin v` is a conference graph if it is strongly regular with parameters
$(v, (v-1)/2, (v-5)/4, (v-1)/4)$. The parameters are stated without division, so that
$v \equiv 1 \pmod 4$ and $v \ge 5$. -/
def IsConferenceGraph {v : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] : Prop :=
  ∃ k ℓ μ, G.IsSRGWith v k ℓ μ ∧ 2 * k + 1 = v ∧ 4 * ℓ + 5 = v ∧ 4 * μ + 1 = v

/-- Sanity check: the $5$-cycle is a conference graph. -/
@[category test, AMS 5]
theorem isConferenceGraph_cycleGraph_five : IsConferenceGraph (cycleGraph 5) :=
  ⟨2, 0, 1,
    { card := rfl
      regular := fun v ↦ by revert v; decide
      of_adj := by decide
      of_not_adj := by unfold Pairwise; decide },
    rfl, rfl, rfl⟩

/--
Does a conference graph exist for every $v > 1$ with $v \equiv 1 \pmod 4$ such that $v$ is a sum
of two squares?
-/
@[category research open, question, AMS 5]
theorem conference_graph_exists :
    ∀ v > 1, v % 4 = 1 → (∃ a b : ℕ, a ^ 2 + b ^ 2 = v) →
      ∃ G : SimpleGraph (Fin v), ∃ _ : DecidableRel G.Adj, IsConferenceGraph G := by
  sorry

end ConferenceGraph
