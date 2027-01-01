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
# Mathoverflow 469713

It is a known result that any loopless graph $G=(V, E)$ with average degree strictly greater than
$2p - 2$ and maximum degree at most $2p - 1$ contains a $p$-regular subgraph for any
prime power $p$.
The question asks whether this statement remains true for $p=6$, which is not a prime power.

*References:*
- [mathoverflow/469713](https://mathoverflow.net/questions/469713), asked by user
  [*AlgebraPhobia*](https://mathoverflow.net/users/526771/algebraphobia).
-/

@[expose] public section

namespace Mathoverflow469713

open scoped Graph in
/--
Does every finite loopless graph $G = (V, E)$ with average degree greater than $10$ and maximum
degree at most $11$ contain a $6$-regular subgraph?
-/
@[category research open, question, AMS 5]
theorem mathoverflow_469713 :
    ∀ (α β : Type) (G : Graph α β) [G.Loopless],
      V(G).Finite → E(G).Finite →
      2 * E(G).ncard > 10 * V(G).ncard →
      (∀ v ∈ V(G), (G.incidenceSet v).ncard ≤ 11) →
      ∃ H ≤ G, V(H).Nonempty ∧ ∀ v ∈ V(H), (H.incidenceSet v).ncard = 6 := by
  sorry

/--
Does every finite simple graph $G = (V, E)$ with average degree greater than $10$ and maximum
degree at most $11$ contain a $6$-regular subgraph?
-/
@[category research open, question, AMS 5]
theorem mathoverflow_469713.variants.simple :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (2 * G.edgeFinset.card > 10 * Fintype.card V) ∧
      (∀ v : V, G.degree v ≤ 11) →
      ∃ (s : Finset V) (H : SimpleGraph V),
        s.Nonempty ∧
        H ≤ G ∧
        (∀ v ∈ s, (H.neighborSet v).ncard = 6) ∧
        (∀ v ∉ s, ∀ w, ¬ H.Adj v w) := by
  sorry

end Mathoverflow469713
