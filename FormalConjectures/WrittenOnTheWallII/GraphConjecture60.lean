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
# Written on the Wall II - Conjecture 60

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture60

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 60](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \gamma(G) + \left\lfloor \tfrac{1}{2} \, \mathrm{tree}(G) \right\rfloor,$$
where $f(G)$ is the order of a largest induced forest, $\gamma(G)$ is the domination number, and
$\mathrm{tree}(G)$ is the order of a largest induced tree.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $0\text{-}4$, $0\text{-}7$,
$0\text{-}8$, $0\text{-}9$, $1\text{-}5$, $1\text{-}6$, $1\text{-}9$, $2\text{-}5$, $2\text{-}6$,
$2\text{-}9$, $3\text{-}7$, $3\text{-}8$, $4\text{-}7$, $4\text{-}8$ and $5\text{-}9$. Here $f = 6$,
$\gamma = 4$ and $\mathrm{tree} = 6$, so the right side is $7$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000111"]
theorem conjecture60 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      G.dominationNumber + G.largestInducedTreeSize / 2 ≤ G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture60
