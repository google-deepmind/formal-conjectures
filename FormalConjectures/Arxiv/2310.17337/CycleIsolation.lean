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
# The `C_k`-isolation number of a graph

A set `D` of vertices of a graph `G` is `C_k`-isolating if the graph obtained from `G` by deleting
the closed neighbourhood of `D` contains no cycle of length `k` as a subgraph. The `C_k`-isolation
number `ι(G, C_k)` is the size of a smallest such set.

Borg and coauthors proved that `ι(G, C₃) ≤ (m + 1) / 5` for every connected graph `G ≄ C₃` with
`m` edges, and Wei, Zhang and Zhao proved `ι(G, C₄) ≤ (m + 1) / 6` for every connected graph
`G ≄ C₄`. They conjecture the general bound `ι(G, C_k) ≤ (m + 1) / (k + 2)` for every connected
graph `G ≄ C_k`.

*Reference:* [On the C₄-isolation number of a graph](https://arxiv.org/abs/2310.17337)

**On the C₄-isolation number of a graph**
by *Xiaohua Wei, Gang Zhang and Biao Zhao*
-/

@[expose] public section

namespace Arxiv.«2310.17337»

open SimpleGraph

/-- `D` is a `C_k`-isolating set of `G`: deleting the closed neighbourhood of `D` leaves a graph
with no (not necessarily induced) copy of the cycle on `k` vertices. -/
def IsCycleIsolating {V : Type*} (G : SimpleGraph V) (k : ℕ) (D : Set V) : Prop :=
  ¬ cycleGraph k ⊑ G.induce {v | v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v}

/-- The `C_k`-isolation number `ι(G, C_k)`: the size of a smallest `C_k`-isolating set. -/
noncomputable def cycleIsolationNumber {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset V, D.card = n ∧ IsCycleIsolating G k D}

/-- **Conjecture 1.5 (Wei–Zhang–Zhao).** If `G` is a connected graph with `m` edges that is not
isomorphic to the `k`-cycle, then `ι(G, C_k) ≤ (m + 1) / (k + 2)`. -/
@[category research open, AMS 5]
theorem cycle_isolation_bound (k : ℕ) (hk : 3 ≤ k) {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hC : ¬ Nonempty (G ≃g cycleGraph k)) :
    (cycleIsolationNumber G k : ℝ) ≤ (Nat.card G.edgeSet + 1) / (k + 2) := by
  sorry

/-- The case `k = 4` of the conjecture holds (Wei–Zhang–Zhao). -/
@[category research solved, AMS 5]
theorem cycle_isolation_bound_four {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hC : ¬ Nonempty (G ≃g cycleGraph 4)) :
    (cycleIsolationNumber G 4 : ℝ) ≤ (Nat.card G.edgeSet + 1) / 6 := by
  sorry

end Arxiv.«2310.17337»
