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
# Mathoverflow 487188: Degrees in infinite graphs isomorphic to their line graphs

Is there a connected graph $G$ on the natural numbers that is isomorphic to its line graph
$L(G)$ and such that every sufficiently large natural number occurs as the degree of some
vertex of $G$?

*References:*
- [mathoverflow/487188](https://mathoverflow.net/questions/487188)
-/

@[expose] public section

namespace Mathoverflow487188

/-- Is there a connected graph on $\mathbb{N}$, isomorphic to its line graph, whose vertex
degrees include every sufficiently large natural number? -/
@[category research open, question, AMS 5]
theorem mathoverflow_487188 :
    ∃ G : SimpleGraph ℕ, G.Connected ∧ Nonempty (G ≃g G.lineGraph) ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ v : ℕ, (G.neighborSet v).ncard = n := by
  sorry

end Mathoverflow487188
