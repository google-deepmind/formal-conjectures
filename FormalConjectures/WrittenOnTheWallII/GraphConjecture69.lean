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
# Written on the Wall II - Conjecture 69

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture69

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 69](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \lambda_{\max}(G) + \left\lfloor \sqrt{\gamma(G)} \right\rfloor,$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $\lambda_{\max}(G)$ is the largest
independence number of the subgraph induced by the neighbours of a vertex, and $\gamma(G)$ is the
domination number.

The claim is false. Take a triangle $abc$ with a leaf at each corner, and two more vertices, each
adjacent to $a$, $b$, $c$ and to a ninth vertex ($9$ vertices). Here $\mathrm{tree} = 4$,
$\lambda_{\max} = 3$ and $\gamma = 4$, so the right side is $5$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture69 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      Finset.univ.sup (fun v => indepNeighborsCard G v) + Nat.sqrt G.dominationNumber ≤
        G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture69
