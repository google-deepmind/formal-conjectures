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
# Mathoverflow 516850: Graphs with exactly half of their spanning subgraphs connected

A spanning subgraph of a simple graph $G$ is a graph on the same vertex set whose edges are
a subset of the edges of $G$. The source asks whether there are infinitely many integers $n$
for which some simple graph on $n$ vertices has exactly half of its spanning subgraphs
connected.

*References:*
- [mathoverflow/516850](https://mathoverflow.net/questions/516850).
- Asked by [*Philip Weiss*](https://mathoverflow.net/users/477593/philip-weiss).
-/

@[expose] public section

namespace Mathoverflow516850

/-- Are there infinitely many $n$ for which some simple graph on $n$ vertices has exactly half
of its spanning subgraphs connected? -/
@[category research open, question, AMS 5]
theorem mathoverflow_516850 :
    {n : ℕ | ∃ G : SimpleGraph (Fin n),
      2 * Nat.card {H : SimpleGraph (Fin n) // H ≤ G ∧ H.Connected} =
        Nat.card {H : SimpleGraph (Fin n) // H ≤ G}}.Infinite := by
  sorry

end Mathoverflow516850
