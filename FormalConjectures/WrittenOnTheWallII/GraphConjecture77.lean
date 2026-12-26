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
# Written on the Wall II - Conjecture 77

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture77

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 77](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \mathrm{dist}_{\mathrm{avg}}(C, V) + \mathrm{ecc}(B) + 1,$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $C$ is the center,
$\mathrm{dist}_{\mathrm{avg}}(C, V)$ is the average of the positive distances from a vertex of $C$
to a vertex, $B$ is the periphery, and $\mathrm{ecc}(B)$ is the largest distance from a vertex
outside $B$ to $B$.

The claim is false: for the bull (a triangle with a leaf at two of its corners, $5$ vertices),
$\mathrm{tree} = 4$, while $\mathrm{dist}_{\mathrm{avg}}(C, V) = 4/3$ and $\mathrm{ecc}(B) = 2$, so
the right side is $13/3$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture77 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PC := (C ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgC := (∑ p ∈ PC, (G.dist p.1 p.2 : ℝ)) / PC.card
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      avgC + eccB + 1 ≤ G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture77
