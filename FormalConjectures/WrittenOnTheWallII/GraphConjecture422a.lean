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
# Written on the Wall II - Conjecture 422a

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (last updated 2 December 2026) lists this conjecture as open. Akmal Bakhodirov's formal
counterexample is registered on Palomar (PALOMAR-2026-12-03-000106).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture422a

open SimpleGraph

/--
WOWII [Conjecture 422a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \alpha(G[V - M]) + 2 \left\lfloor \frac{|E(G[M])|}{3} \right\rfloor,$$
where $i(G)$ is the independent domination number (the minimum size of an independent dominating
set), $\alpha(H)$ is the independence number of $H$, and $M$ is the set of vertices of maximum
degree.

The claim is false: Akmal Bakhodirov gave a connected counterexample on 63 vertices, built from the Fano
plane.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000106"]
theorem conjecture422a :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
      G.indepDominationNumber ≤
        (G.induce (↑Mᶜ : Set α)).indepNum + 2 * ((internalEdges G M).card / 3) := by
  sorry

end WrittenOnTheWallII.GraphConjecture422a
