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
# Written on the Wall II - Conjecture 83

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture83

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 83](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge 1 + \mathrm{dist}_{\mathrm{avg}}(C, V) \cdot \lambda_{\min}(G),$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $C$ is the center,
$\mathrm{dist}_{\mathrm{avg}}(C, V)$ is the average of the positive distances from a vertex of $C$
to a vertex, and $\lambda_{\min}(G)$ is the smallest independence number of the subgraph induced by
the neighbours of a vertex. The minimum is attained, so the claim says that some vertex $v$
satisfies the bound with $\lambda(v)$ in place of $\lambda_{\min}(G)$.

The claim is false already for the $4$-cycle: $\mathrm{tree}(C_4) = 3$, while
$\mathrm{dist}_{\mathrm{avg}}(C, V) = 4/3$ and $\lambda_{\min} = 2$, so the right side is $11/3$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture83 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let PC := (C ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgC := (∑ p ∈ PC, (G.dist p.1 p.2 : ℝ)) / PC.card
      ∃ v, 1 + avgC * indepNeighborsCard G v ≤ G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture83
