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
# Written on the Wall II - Conjecture 265

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture265

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 265](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ with $\delta(G) \le 3$,
$$\gamma_t(G) \ge \left\lfloor 2\, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rfloor,$$
where $\gamma_t(G)$ is the total domination number, $\delta(G)$ is the minimum degree, $B$ is the
periphery (the vertices of maximum eccentricity), and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the
average of the positive distances $\mathrm{dist}(b, v)$ with $b \in B$ and $v \in V$.

The claim is false already for the path $P_3$: $\gamma_t(P_3) = 2$, while $B$ is the two end
vertices, $\mathrm{dist}_{\mathrm{avg}}(B, V) = 3/2$, and the right side is $3$.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000053"]
theorem conjecture265 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card α → G.minDegree ≤ 3 →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let P := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      ⌊2 * (∑ p ∈ P, (G.dist p.1 p.2 : ℝ)) / P.card⌋ ≤
        (G.totalDominationNumber : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture265
