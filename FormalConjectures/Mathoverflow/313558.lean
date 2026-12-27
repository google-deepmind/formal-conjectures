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
# Mathoverflow 313558: Distinguishing edge colourings of biconnected graphs

An edge colouring of a graph, not necessarily proper, is distinguishing if the only
automorphism preserving it is the identity. Let $\Delta$ and $\delta$ be the maximum and
minimum degrees.

Is it true that every biconnected graph has a distinguishing edge colouring with
$1 + \lceil \Delta^{1/\delta} \rceil$ colours?

The problem is from the Lviv Scottish Book (Imrich, Kalinowski and Pilśniak, 2018).
Alikhani and Soltani claimed a proof of the stronger bound for connected graphs with
minimum degree at least $2$, but Imrich, Kalinowski, Pilśniak and Woźniak (2020) found
two errors and several gaps in that argument and restated the bound as a conjecture.
The square-root case $\delta = 2$ was proved by them for connected graphs with no pendant
edges.

We require at least $3$ vertices: $K_2$ is connected after deleting a vertex, but its
unique non-identity automorphism preserves every colouring of its single edge.

*References:*
- [mathoverflow/313558](https://mathoverflow.net/questions/313558).
- W. Imrich, R. Kalinowski, M. Pilśniak and M. Woźniak, *The distinguishing index of
  connected graphs without pendant edges*, Ars Math. Contemp. 18 (2020), 117--126.
-/

@[expose] public section

namespace Mathoverflow313558

open SimpleGraph

/-- A finite graph is biconnected if it is connected and remains connected after deleting
any one vertex. -/
def Biconnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v : V, (G.induce {v}ᶜ).Connected

/-- An edge colouring is distinguishing if only the identity automorphism preserves it. -/
def DistinguishingEdgeColouring {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (c : Sym2 V → Fin k) : Prop :=
  ∀ σ : G ≃g G, (∀ e ∈ G.edgeSet, c (Sym2.map σ e) = c e) → σ = SimpleGraph.Iso.refl

/--
Does every biconnected graph on at least $3$ vertices have a distinguishing edge colouring
with $1 + \lceil \Delta^{1/\delta} \rceil$ colours?
-/
@[category research open, question, AMS 5]
theorem mathoverflow_313558 :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      3 ≤ Fintype.card V → Biconnected G →
        ∃ c : Sym2 V →
          Fin (1 + ⌈(G.maxDegree : ℝ) ^ ((1 : ℝ) / (G.minDegree : ℝ))⌉₊),
          DistinguishingEdgeColouring G c := by
  sorry

end Mathoverflow313558
