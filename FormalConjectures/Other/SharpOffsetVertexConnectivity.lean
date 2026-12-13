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
# Sharp vertex connectivity of finite bipartite offset graphs

*Reference:* [P051, The Scottish Book]
(https://github.com/gsidoine/the-scottish-book/blob/1bf57ebb83a786f29a148b6571ee2fbeed6cfbbd/problems/graph-theory/P051-sharp-offset-vertex-connectivity.md)
-/

@[expose] public section

namespace SharpOffsetVertexConnectivity

open SimpleGraph

/--
Let $k \geq 3$ and let $D$ contain at least $k$ negative and $k$ nonnegative integers.
If $m \geq \max D - \min D - k + 1$, every connected component of the bipartite
offset graph is $k$-vertex-connected.

The span bound is written as $e-d+1\leq m+k$ for all $d,e\in D$.
The hypothesis that $D$ is nonempty follows from the two sign-count bounds.
-/
@[category research open, question, AMS 5]
theorem sharp_vertex_connectivity (D : Finset ℤ) (m k : ℕ)
    (hk : 3 ≤ k)
    (hneg : k ≤ (D.filter (· < 0)).card)
    (hnonneg : k ≤ (D.filter (0 ≤ ·)).card)
    (hspan : ∀ d ∈ D, ∀ e ∈ D, e - d + 1 ≤ (m : ℤ) + (k : ℤ)) :
    ∀ C : (bipartiteOffsetGraph m D).ConnectedComponent,
      letI : Fintype C := Fintype.ofFinite C
      C.toSimpleGraph.IsKConnected k := by
  sorry

end SharpOffsetVertexConnectivity
