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
# Written on the Wall II - Conjecture 289

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture289

open SimpleGraph

/--
WOWII [Conjecture 289](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le p(G) + \lceil b(G) / 2 \rceil,$$
where $\gamma_t(G)$ is the total domination number, $p(G)$ is the path covering number, and $b(G)$
is the order of a largest induced bipartite subgraph.

The claim is false. Take four $5$-cycles $c^i_0 \dots c^i_4$ ($i = 1, \dots, 4$) and join $c^i_3$ to
$c^{i+1}_2$ for $i = 1, 2, 3$ ($20$ vertices). The graph has a Hamiltonian path, so $p = 1$, and
$b = 16$. Here $\gamma_t = 10$, while the right side is $9$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000290&version=1"]
theorem conjecture289 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      (G.totalDominationNumber : ℤ) ≤ G.pathCoverNumber + ⌈G.b / 2⌉ := by
  sorry

end WrittenOnTheWallII.GraphConjecture289
