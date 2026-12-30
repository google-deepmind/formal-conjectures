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
# Written on the Wall II - Conjecture 56

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture56

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 56](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \left\lceil \sqrt{\mathrm{dist}_{\max}(A) \, \bigl(1 + \deg_{\mathrm{avg}}(\overline{G})\bigr)}
\right\rceil,$$
where $f(G)$ is the order of a largest induced forest, $A$ is the set of vertices of minimum
degree, $\mathrm{dist}_{\max}(A)$ is the largest distance between two vertices of $A$, and
$\deg_{\mathrm{avg}}(\overline{G})$ is the average degree of the complement.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $02, 04, 06, 08, 09,
13, 15, 17, 19, 24, 26, 28, 35, 37, 39, 46, 48, 57, 59, 68, 79$. Here $f = 4$,
$A = \{1, \dots, 8\}$, $\mathrm{dist}_{\max}(A) = 3$ and $\deg_{\mathrm{avg}}(\overline{G}) = 24/5$, so
the right side is $\lceil \sqrt{87/5} \rceil = 5$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture56 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := {v | G.degree v = G.minDegree}
      let avgc := (∑ v, (Gᶜ.degree v : ℝ)) / Fintype.card α
      (⌈Real.sqrt (distMaxSet G A * (1 + avgc))⌉ : ℤ) ≤ G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture56
