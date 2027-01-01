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
# Written on the Wall II - Conjecture 88

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture88

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 88](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n$ vertices,
$$b(G) \le 1 + \lambda_{\mathrm{avg}}(G) + \deg_{\mathrm{avg}}(\overline{G}),$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $\lambda_{\mathrm{avg}}(G)$ is
the average of $\lambda(v)$, where $\lambda(v)$ is the independence number of the subgraph induced
by the neighbours of $v$, and $\deg_{\mathrm{avg}}(\overline{G})$ is the average degree of the
complement.

The claim is false already for the butterfly (two triangles sharing a vertex, $5$ vertices): $b =
4$, while $\lambda_{\mathrm{avg}} = 6/5$ and $\deg_{\mathrm{avg}}(\overline{G}) = 8/5$, so the right
side is $19/5$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000111"]
theorem conjecture88 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      G.b ≤ 1 + (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α +
        (∑ v, (Gᶜ.degree v : ℝ)) / Fintype.card α := by
  sorry

end WrittenOnTheWallII.GraphConjecture88
