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
# Written on the Wall II - Conjecture 28

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture28

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 28](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$b(G) \ge \mathrm{dist}_{\min}(A) + \mathrm{dist}_{\min}(M)^{1/4},$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $A$ and $M$ are the sets of
vertices of minimum and maximum degree, and $\mathrm{dist}_{\min}(X)$ is the smallest distance
between two distinct vertices of $X$ ($0$ if $X$ has fewer than two vertices).

The claim is false. Take the vertices $0, \dots, 7$ and the edges $02, 04, 06, 07, 13, 15, 16, 17,
24, 26, 27, 35, 36, 37, 46, 57$. Here $b = 4$, $A = \{4, 5\}$ at distance $3$ and $M = \{6, 7\}$ at
distance $2$, so the right side is $3 + 2^{1/4} > 4$.
-/
@[category research solved, AMS 5]
theorem conjecture28 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
      let dA := sInf {d | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.dist u v = d}
      let dM := sInf {d | ∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ G.dist u v = d}
      (dA : ℝ) + (dM : ℝ) ^ (1 / 4 : ℝ) ≤ G.b := by
  sorry

end WrittenOnTheWallII.GraphConjecture28
