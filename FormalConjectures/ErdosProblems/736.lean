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
# Erdős Problem 736

*References:*
- [erdosproblems.com/736](https://www.erdosproblems.com/736)
- [KoSh05] Komjáth, Péter and Shelah, Saharon, *Finite subgraphs of uncountably chromatic
  graphs*. J. Graph Theory (2005), 28--38.
-/

@[expose] public section

open Cardinal SimpleGraph

universe u

namespace Erdos736

/--
Let $G$ be a graph with chromatic number $\aleph_1$. Is there, for every cardinal number $m$, some
graph $G_m$ of chromatic number $m$ such that every finite subgraph of $G_m$ is a subgraph of $G$?

A conjecture of Walter Taylor.

Komjáth [KoSh05] proved that it is consistent that the answer is no, in that there exists a graph
$G$ with chromatic number $\aleph_1$ such that if $H$ is any graph all of whose finite subgraphs
are subgraphs of $G$ then $H$ has chromatic number $\leq \aleph_2$. So the statement below is not
provable in ZFC (if ZFC is consistent).

"Subgraph" means a not necessarily induced subgraph, that is, containment `⊑`. Every finite
subgraph of $G_m$ is a subgraph of the subgraph of $G_m$ induced on its vertex set, so it suffices
to consider induced subgraphs on finite vertex sets.
-/
@[category research open, question, AMS 3 5]
theorem erdos_736 :
    ∀ (V : Type u) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
      ∀ m : Cardinal.{u}, ∃ (W : Type u) (H : SimpleGraph W),
        H.chromaticCardinal = m ∧ ∀ s : Set W, s.Finite → H.induce s ⊑ G := by
  sorry

/--
The more general problem replaces $\aleph_1$ with any uncountable cardinal $\kappa$.
-/
@[category research open, question, AMS 3 5]
theorem erdos_736.variants.uncountable :
    ∀ (V : Type u) (G : SimpleGraph V), ℵ₀ < G.chromaticCardinal →
      ∀ m : Cardinal.{u}, ∃ (W : Type u) (H : SimpleGraph W),
        H.chromaticCardinal = m ∧ ∀ s : Set W, s.Finite → H.induce s ⊑ G := by
  sorry

end Erdos736
