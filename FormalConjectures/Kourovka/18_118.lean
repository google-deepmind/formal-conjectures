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
# Problem 18.118

by P. Shumyatsky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.118.
-/

@[expose] public section

namespace Kourovka.«18.118»

/--
Let $G$ be a profinite group such that $G/Z(G)$ is periodic. Is $[G, G]$ necessarily periodic?

A profinite group is a compact, Hausdorff, totally disconnected topological group. The
quotient $G/Z(G)$ is periodic if and only if for every $g \in G$ some positive power $g^n$
lies in $Z(G)$, and
$[G, G]$ is periodic if every element of the derived subgroup has finite order.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_118 :
    ∀ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G),
      (∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ Subgroup.center G) →
      ∀ g ∈ commutator G, IsOfFinOrder g := by
  sorry

end Kourovka.«18.118»
