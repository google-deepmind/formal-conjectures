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
# Written on the Wall II - Conjecture 394

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open. Yuekun Wang refuted it with a
counterexample on 12 vertices:
[doi:10.5281/zenodo.24908227](https://doi.org/10.5281/zenodo.24908227).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture394

open SimpleGraph

/--
WOWII [Conjecture 394](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le \mu(G) + |E(G[A_2])| + |M|,$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$), $\mu(H)$ is the matching number of $H$,
$A_2$ is the set of vertices of degree two, and $M$ is the set of vertices of minimum local
independence. The local independence $l(v)$ is the independence number of the subgraph induced
by the neighbourhood of $v$.

The claim is false: Yuekun Wang gave a counterexample on 12 vertices with 15 edges, graph6
`KL_GGS@@GOs?`. It is triangle-free, so $l(v) = \deg(v)$, and its only vertex of degree one forms
$M$. Here $\gamma_2 = 7$, $\mu = 5$ and no two vertices of degree two are adjacent, so the right
side is $6$.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000039&version=1"]
theorem conjecture394 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let A2 := Finset.univ.filter fun v => G.degree v = 2
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w
      (G.kDominationNumber 2 : ℝ) ≤ G.matchingNumber + (internalEdges G A2).card + M.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture394
