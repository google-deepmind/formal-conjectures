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
# Written on the Wall II - Conjecture 82

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture82

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 82](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge 2 \left\lceil \tfrac{1}{3} \bigl(2 \, \mathrm{ecc}(B) + 1\bigr) \right\rceil,$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $B$ is the periphery (the vertices of
maximum eccentricity), and $\mathrm{ecc}(B)$ is the largest distance from a vertex outside $B$ to $B$.
The statement assumes at least two vertices, because it fails trivially for $K_1$.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}6$, $0\text{-}7$,
$0\text{-}10$, $1\text{-}6$, $1\text{-}8$, $2\text{-}7$, $3\text{-}8$, $4\text{-}9$, $4\text{-}10$, $5\text{-}9$,
$6\text{-}10$. Here $\mathrm{tree} = 8$, $B = \{3, 5\}$ and $\mathrm{ecc}(B) = 6$, so the right side is
$2 \lceil 13/3 \rceil = 10$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture82 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      2 * ⌈((2 * eccB + 1 : ℕ) : ℝ) / 3⌉ ≤ (G.largestInducedTreeSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture82
