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
# Written on the Wall II - Conjecture 275

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture275

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 275](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ with $\mathrm{girth}(G) \ge 6$,
$$\gamma_t(G) \ge \delta(G^2) - 1,$$
where $\gamma_t(G)$ is the total domination number and $\delta(G^2)$ is the minimum degree of the
square of $G$. Here $\mathrm{girth}(G)$ is the length of a shortest cycle, and
`SimpleGraph.girth` is $0$ for an acyclic graph, so trees are excluded.

The claim is false. Let $G$ consist of two vertices $a$ and $b$ joined by four internally disjoint
paths of length $3$, so $n = 10$ and $\mathrm{girth}(G) = 6$. Then
$\gamma_t(G) = 4$, while every vertex has at least $6$ vertices within distance $2$, so
$\delta(G^2) - 1 = 5$.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000053"]
theorem conjecture275 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α),
      G.Connected → 6 ≤ G.girth →
      ((graphSquare G).minDegree : ℤ) - 1 ≤ G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture275
