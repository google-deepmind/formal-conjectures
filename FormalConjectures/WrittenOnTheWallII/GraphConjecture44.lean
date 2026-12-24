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
# Written on the Wall II - Conjecture 44

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture44

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 44](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \alpha(G) + \left\lfloor \tfrac{1}{2} \, \mathrm{ecc}_{\mathrm{avg}}(G) \right\rfloor,$$
where $f(G)$ is the order of a largest induced forest, $\alpha(G)$ is the independence number, and
$\mathrm{ecc}_{\mathrm{avg}}(G)$ is the average eccentricity.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}7$, $0\text{-}9$,
$1\text{-}7$, $1\text{-}9$, $2\text{-}7$, $2\text{-}10$, $3\text{-}8$, $3\text{-}10$, $4\text{-}8$, $4\text{-}10$,
$5\text{-}8$, $6\text{-}9$. Here $f = 9$, $\alpha = 7$ and $\mathrm{ecc}_{\mathrm{avg}} = 68/11$, so the right
side is $7 + \lfloor 34/11 \rfloor = 10$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture44 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let avgecc := (∑ v, ((G.eccent v).toNat : ℝ)) / Fintype.card α
      (G.indepNum : ℤ) + ⌊avgecc / 2⌋ ≤ G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture44
