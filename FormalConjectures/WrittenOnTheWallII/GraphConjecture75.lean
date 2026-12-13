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
# Written on the Wall II - Conjecture 75

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture75

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 75](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \frac{b(G)}{\lfloor \deg_{\mathrm{avg}}(G) \rfloor},$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $b(G)$ is the order of a largest
induced bipartite subgraph, and $\deg_{\mathrm{avg}}(G)$ is the average degree.

The claim is false. Take the vertices $0, \dots, 22$ and join each vertex $v \ge 6$ to two
consecutive vertices of $0, \dots, 5$: $6, 7$ to $0, 1$; $8, \dots, 11$ to $1, 2$; $12, \dots, 16$
to $2, 3$; $17, \dots, 20$ to $3, 4$; and $21, 22$ to $4, 5$. The graph is bipartite, so $b = 23$.
It has $34$ edges, so $\lfloor \deg_{\mathrm{avg}} \rfloor = \lfloor 68/23 \rfloor = 2$ and the
right side is $23/2$. An induced tree keeps at most one common neighbour of two consecutive vertices
of $0, \dots, 5$, and $\mathrm{tree} = 11$, attained by the path
$0, 6, 1, 8, 2, 12, 3, 17, 4, 21, 5$.
-/
@[category research solved, AMS 5]
theorem conjecture75 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let degAvg := (∑ v, (G.degree v : ℝ)) / Fintype.card α
      G.b / (⌊degAvg⌋ : ℝ) ≤ G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture75
