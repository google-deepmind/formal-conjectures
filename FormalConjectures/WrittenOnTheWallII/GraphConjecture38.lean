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
# Written on the Wall II - Conjecture 38

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture38

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 38](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \left\lceil \tfrac{1}{2} \bigl(\mathrm{res}(G) + b(G)\bigr) \right\rceil,$$
where $f(G)$ is the order of a largest induced forest, $\mathrm{res}(G)$ is the residue, and $b(G)$
is the order of a largest induced bipartite subgraph.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $05, 06, 07, 08, 09,
15, 16, 17, 18, 19, 26, 27, 28, 29, 37, 38, 39, 48, 49$. This graph is bipartite, so $b = 10$.
Here $f = 6$ and $\mathrm{res} = 3$, so the right side is $\lceil 13/2 \rceil = 7$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture38 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (⌈((G.residue + G.largestInducedBipartiteSubgraphSize : ℕ) : ℝ) / 2⌉ : ℤ) ≤
        G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture38
