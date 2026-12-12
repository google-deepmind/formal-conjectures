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
# Written on the Wall II - Conjecture 422d

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (last updated 2 December 2026) lists this conjecture as open, with a counterexample
submitted on 28 November 2026 that has not been reviewed. Ronak Patel's formal counterexample is
registered on Palomar (PALOMAR-2026-11-28-000020).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture422d

open SimpleGraph

/--
WOWII [Conjecture 422d](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \alpha(G[V - D]) + \left\lfloor \frac{|E(G[D])| + 1}{3} \right\rfloor,$$
where $i(G)$ is the independent domination number (the minimum size of an independent dominating
set), $\alpha(H)$ is the independence number of $H$, and $D$ is the set of vertices $v$ whose
closed neighbourhood $N[v]$ contains $N[u]$ for some vertex $u \ne v$.

The claim is false: Ronak Patel gave a connected counterexample on 16 vertices.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000020"]
theorem conjecture422d :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      let D := Finset.univ.filter fun v => ∃ u, u ≠ v ∧
        insert u (G.neighborFinset u) ⊆ insert v (G.neighborFinset v)
      G.indepDominationNumber ≤
        (G.induce (↑Dᶜ : Set α)).indepNum + ((internalEdges G D).card + 1) / 3 := by
  sorry

end WrittenOnTheWallII.GraphConjecture422d
