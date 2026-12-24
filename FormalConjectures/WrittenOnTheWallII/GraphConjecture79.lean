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
# Written on the Wall II - Conjecture 79

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture79

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 79](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge (n \bmod 2) \left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(G) \right\rceil,$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $n$ is the number of vertices, and
$\mathrm{dist}_{\mathrm{avg}}(G)$ is the average distance between two distinct vertices.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}4$, $0\text{-}8$,
$1\text{-}5$, $1\text{-}8$, $1\text{-}9$, $1\text{-}10$, $2\text{-}6$, $2\text{-}9$, $3\text{-}7$, $3\text{-}10$,
$4\text{-}8$, $6\text{-}9$, $7\text{-}10$, $8\text{-}9$, $8\text{-}10$, $9\text{-}10$. Here $\mathrm{tree} = 4$ and
$\mathrm{dist}_{\mathrm{avg}} = 112/55$, so the right side is $\lceil 224/55 \rceil = 5$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture79 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ((Fintype.card α % 2 : ℕ) : ℤ) * ⌈2 * G.averageDistance⌉ ≤ G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture79
