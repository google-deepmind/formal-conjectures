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
induced bipartite subgraph, and $\deg_{\mathrm{avg}}(G)$ is the average degree. The statement
assumes at least two vertices, so that $\lfloor \deg_{\mathrm{avg}}(G) \rfloor \ge 1$.

The claim is false. Take the vertices $0, \dots, 22$ and join each vertex $v \ge 6$ to two
consecutive vertices of $0, \dots, 5$: $6, 7$ to $0, 1$; $8, \dots, 11$ to $1, 2$; $12, \dots, 16$
to $2, 3$; $17, \dots, 20$ to $3, 4$; and $21, 22$ to $4, 5$. The graph is bipartite, so $b = 23$.
It has $34$ edges, so $\lfloor \deg_{\mathrm{avg}} \rfloor = \lfloor 68/23 \rfloor = 2$ and the
right side is $23/2$. An induced tree with no vertex among $0, \dots, 5$ is a single vertex, since
the other vertices are pairwise non-adjacent. Otherwise the vertices of $0, \dots, 5$ in the tree
form an interval $i, \dots, j$, since leaving out a vertex in between disconnects the two sides. If
both vertices of a consecutive pair are kept, at most one of their common neighbours is kept. If
only one of them is kept, all their common neighbours can be leaves. The group just before $i$ has
at most $2i$ vertices and the group just after $j$ at most $2(5 - j)$. So the tree has at most
$2(j - i) + 1 + 2i + 2(5 - j) = 11$ vertices, and the path $0, 6, 1, 8, 2, 12, 3, 17, 4, 21, 5$
attains $\mathrm{tree} = 11$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture75 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let degAvg := (∑ v, (G.degree v : ℝ)) / Fintype.card α
      G.b / (⌊degAvg⌋ : ℝ) ≤ G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture75
