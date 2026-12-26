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
# Written on the Wall II - Conjecture 70

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture70

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 70](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \left\lfloor \mathrm{dist}_{\mathrm{avg}}(C, V) \right\rfloor + \lambda_{\max}(G),$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $C$ is the center,
$\mathrm{dist}_{\mathrm{avg}}(C, V)$ is the average of the positive distances from a vertex of $C$ to a
vertex, and $\lambda_{\max}(G)$ is the largest independence number of the subgraph induced by the
neighbours of a vertex. The maximum is attained, so the claim says that every vertex $v$ satisfies
the bound with $\lambda(v)$ in place of $\lambda_{\max}(G)$.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}7$, $0\text{-}9$,
$1\text{-}8$, $2\text{-}8$, $3\text{-}9$, $4\text{-}9$, $5\text{-}9$, $6\text{-}9$ and $i\text{-}10$ for
$1 \le i \le 6$. Here $\mathrm{tree} = 7$, $C = \{3, 4, 5, 6\}$, $\mathrm{dist}_{\mathrm{avg}}(C, V) = 2$ and
$\lambda(10) = 6$, so the right side is $8$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture70 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let PC := (C ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgC := (∑ p ∈ PC, (G.dist p.1 p.2 : ℝ)) / PC.card
      ∀ v, ⌊avgC⌋ + indepNeighborsCard G v ≤ (G.largestInducedTreeSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture70
