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
# Written on the Wall II - Conjecture 422c

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open. Zixuan He refuted it in a
preprint: [doi:10.5281/zenodo.24670208](https://doi.org/10.5281/zenodo.24670208).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture422c

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 422c](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \alpha(G[A]) + 2 \left\lfloor \frac{\Delta(G[V - A])}{3} \right\rfloor,$$
where $i(G)$ is the independent domination number (the minimum size of an independent dominating
set), $\alpha(H)$ is the independence number of $H$, $A$ is the set of vertices of degree at most
$n/2$, and $\Delta(H)$ is the maximum degree of $H$ ($0$ when $H$ has no vertices).

The claim is false: Zixuan He gave a counterexample on 162 vertices, the complete join of two
copies of $K_9$ with eight leaves attached to each clique vertex. Here $A$ is empty,
$\Delta(G) = 97$ and $i(G) = 65 > 64$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000057"]
theorem conjecture422c :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      let A := Finset.univ.filter fun v => 2 * G.degree v ≤ Fintype.card α
      G.indepDominationNumber ≤
        (G.induce (↑A : Set α)).indepNum + 2 * ((G.induce (↑Aᶜ : Set α)).maxDegree / 3) := by
  sorry

end WrittenOnTheWallII.GraphConjecture422c
