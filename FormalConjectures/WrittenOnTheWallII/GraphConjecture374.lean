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
# Written on the Wall II - Conjecture 374

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture374

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 374](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \ge \mathrm{dist}_{\mathrm{avg}}(B) + \mathrm{median}(T),$$
where $\gamma_t(T)$ is the total domination number, $B$ is the periphery (the vertices of maximum
eccentricity), $\mathrm{dist}_{\mathrm{avg}}(B)$ is the average distance to $B$ over the vertices
outside $B$, and $\mathrm{median}(T)$ is the median of the degree sequence.

The claim is false already for the path $P_4$. Here $\gamma_t(P_4) = 2$, while $B$ is the two end
vertices, $\mathrm{dist}_{\mathrm{avg}}(B) = 1$, and the median degree is $3/2$.
-/
@[category research solved, AMS 5]
theorem conjecture374 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let O := Finset.univ.filter fun v => v ∉ B
      let d := degreeSequence G
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      (∑ v ∈ O, (sInf {d | ∃ x ∈ B, G.dist x v = d} : ℝ)) / O.card + median ≤
        G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture374
