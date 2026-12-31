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
# Written on the Wall II - Conjecture 52

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture52

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 52](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n$ vertices,
$$f(G) \ge \left\lceil \left(\mathrm{dd}(G) + 1 + (n \bmod \Delta(G))\right) / 2 \right\rceil,$$
where $f(G)$ is the order of a largest induced forest, $\mathrm{dd}(G)$ is the number of distinct
degrees, and $\Delta(G)$ is the maximum degree.

The statement assumes at least two vertices, since $\Delta(K_1) = 0$ and $n \bmod 0$ is undefined.

The claim is false. Take the vertices $0, \dots, 8$ and the edges $02, 04, 06, 07, 08, 13, 15, 17,
18, 24, 26, 27, 28, 35, 38, 46, 47, 48, 67, 68, 78$. Here $f = 4$, there are $6$ distinct degrees,
and $\Delta = 7$, so the right side is $\lceil 9/2 \rceil = 5$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture52 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      let dd := (Finset.univ.image fun v => G.degree v).card
      (⌈((dd + 1 + Fintype.card α % G.maxDegree : ℕ) : ℝ) / 2⌉ : ℤ) ≤
        G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture52
