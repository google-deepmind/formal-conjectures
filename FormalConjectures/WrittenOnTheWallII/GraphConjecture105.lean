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
# Written on the Wall II - Conjecture 105

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture105

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 105](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\alpha(G) \le \mathrm{tree}(G) \sqrt{\gamma(G)} - 1,$$
where $\alpha(G)$ is the independence number, $\mathrm{tree}(G)$ is the order of a largest induced
tree, and $\gamma(G)$ is the domination number. The statement assumes two vertices, since $K_1$
gives $1 \le 0$.

The claim is false. Take the vertices $0, \dots, 17$ and the edges $0\text{-}1$, $0\text{-}2$,
$0\text{-}3$, $0\text{-}4$, $0\text{-}5$, $0\text{-}6$, $0\text{-}12$, $0\text{-}13$, $0\text{-}14$,
$0\text{-}15$, $0\text{-}16$, $0\text{-}17$, $1\text{-}7$, $1\text{-}8$, $1\text{-}9$,
$1\text{-}10$, $1\text{-}11$, $1\text{-}12$, $1\text{-}13$, $1\text{-}14$, $1\text{-}15$,
$1\text{-}16$ and $1\text{-}17$. This is two adjacent vertices $0, 1$ with five leaves each and six
common neighbours. Here $\alpha = 16$, $\mathrm{tree} = 12$ and $\gamma = 2$, so the right side is
$12 \sqrt{2} - 1 < 16$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000061"]
theorem conjecture105 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.indepNum : ℝ) ≤ G.largestInducedTreeSize * Real.sqrt G.dominationNumber - 1 := by
  sorry

end WrittenOnTheWallII.GraphConjecture105
