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
# Written on the Wall II - Conjecture 73

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture73

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 73](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \left\lfloor \tfrac{1}{2} \, \mathrm{ecc}_{\mathrm{avg}}(G) \right\rfloor + \lambda_{\max}(G),$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $\mathrm{ecc}_{\mathrm{avg}}(G)$ is the
average eccentricity, and $\lambda_{\max}(G)$ is the largest independence number of the subgraph
induced by the neighbours of a vertex. The maximum is attained, so the claim says that every vertex
$v$ satisfies the bound with $\lambda(v)$ in place of $\lambda_{\max}(G)$.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}8$, $1\text{-}8$,
$2\text{-}8$, $3\text{-}8$, $4\text{-}9$, $5\text{-}9$, $6\text{-}9$, $7\text{-}9$ and $i\text{-}10$ for
$i \in \{0, 1, 2, 4, 5, 6\}$. Here $\mathrm{tree} = 7$, $\mathrm{ecc}_{\mathrm{avg}} = 49/11$ and
$\lambda(10) = 6$, so the right side is $\lfloor 49/22 \rfloor + 6 = 8$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture73 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let avgecc := (∑ v, ((G.eccent v).toNat : ℝ)) / Fintype.card α
      ∀ v, ⌊avgecc / 2⌋ + indepNeighborsCard G v ≤ (G.largestInducedTreeSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture73
