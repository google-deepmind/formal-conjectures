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
# Written on the Wall II - Conjecture 95

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture95

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 95](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\alpha(G) \le \left\lceil f(G) - \ln \mathrm{path}(G) \right\rceil,$$
where $\alpha(G)$ is the independence number, $f(G)$ is the order of a largest induced forest, and
$\mathrm{path}(G)$ is the order of a largest induced path.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}6$, $0\text{-}7$,
$1\text{-}6$, $1\text{-}7$, $1\text{-}8$, $1\text{-}9$, $2\text{-}7$, $2\text{-}8$, $3\text{-}8$,
$3\text{-}9$, $4\text{-}8$, $4\text{-}9$, $5\text{-}9$, $6\text{-}10$, $7\text{-}10$, $8\text{-}10$
and $9\text{-}10$. Here $\alpha = 7$, $f = 8$ and $\mathrm{path} = 8$, so the right side is
$\lceil 8 - \ln 8 \rceil = 6$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000061"]
theorem conjecture95 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.indepNum : ℤ) ≤ ⌈(G.largestInducedForestSize : ℝ) - Real.log G.path⌉ := by
  sorry

end WrittenOnTheWallII.GraphConjecture95
