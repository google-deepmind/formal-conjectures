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
# Written on the Wall II - Conjecture 42

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture42

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 42](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil,$$
where $f(G)$ is the order of a largest induced forest, $B$ is the periphery (the vertices of
maximum eccentricity), and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the positive
distances from a vertex of $B$ to a vertex.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $04, 07, 09, 15, 18,
26, 28, 37, 47, 49, 58, 69, 79$. Here $f = 7$, $B = \{1, 3, 5\}$ and
$\mathrm{dist}_{\mathrm{avg}}(B, V) = 95/27$, so the right side is $\lceil 190/27 \rceil = 8$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture42 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (⌈2 * avgB⌉ : ℤ) ≤ G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture42
