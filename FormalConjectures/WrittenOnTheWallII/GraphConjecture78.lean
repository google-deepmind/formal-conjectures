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
# Written on the Wall II - Conjecture 78

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture78

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 78](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \left\lceil \frac{\mathrm{path}(G)}{3} + \lambda_{\max}(G) - 1 \right\rceil,$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $\mathrm{path}(G)$ is the order of a
largest induced path, and $\lambda_{\max}(G)$ is the largest independence number of the subgraph
induced by the neighbours of a vertex. The maximum is attained, so the claim says that every
vertex $v$ satisfies the bound with $\lambda(v)$ in place of $\lambda_{\max}(G)$.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $06, 07, 09, 16, 18,
19, 27, 29, 38, 39, 49, 59, 69, 79$. Here $\mathrm{tree} = 7$, $\mathrm{path} = 7$ and
$\lambda(9) = 6$, so the right side is $\lceil 22/3 \rceil = 8$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture78 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ∀ v, (⌈(path G : ℝ) / 3 + indepNeighborsCard G v - 1⌉ : ℤ) ≤ G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture78
