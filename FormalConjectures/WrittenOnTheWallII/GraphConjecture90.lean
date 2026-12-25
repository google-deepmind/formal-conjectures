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
# Written on the Wall II - Conjecture 90

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture90

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 90](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n$ vertices,
$$b(G) \le \tfrac{1}{2} f(G) \left\lfloor 2^{\lambda_{\mathrm{avg}}(G)} \right\rfloor,$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $f(G)$ is the order of a largest
induced forest, and $\lambda_{\mathrm{avg}}(G)$ is the average of $\lambda(v)$, where $\lambda(v)$
is the independence number of the subgraph induced by the neighbours of $v$. The statement
assumes $n \ge 2$, since for $K_1$ the right side is $1/2$.

The claim is false. Take the vertices $0, \dots, 8$ and the edges $03, 04, 07, 08, 15, 16, 18, 25,
26, 34, 37, 38, 47, 48, 58, 78$. Here $b = 6$ and $f = 5$, while $\lambda_{\mathrm{avg}} = 14/9$, so
$\lfloor 2^{14/9} \rfloor = 2$ and the right side is $5$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000111"]
theorem conjecture90 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      let lamAvg := (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α
      G.b ≤ G.largestInducedForestSize * ⌊(2 : ℝ) ^ lamAvg⌋ / 2 := by
  sorry

end WrittenOnTheWallII.GraphConjecture90
