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
# Written on the Wall II - Conjecture 51

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture51

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 51](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \mathrm{diam}(G) + \left\lfloor \tfrac{1}{3} \mathrm{dd}(G) \right\rfloor,$$
where $f(G)$ is the order of a largest induced forest and $\mathrm{dd}(G)$ is the number of distinct
degrees.

The claim is false. Take the vertices $0, \dots, 8$ and the edges $03, 05, 07, 08, 14, 16, 18, 27,
35, 37, 38, 46, 48, 57, 58, 78$. Here $f = 5$, the diameter is $4$, and there are $6$ distinct
degrees, so the right side is $6$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture51 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      G.diam + (Finset.univ.image fun v => G.degree v).card / 3 ≤ G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture51
