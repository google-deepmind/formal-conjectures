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
# Written on the Wall II - Conjecture 53

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture53

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 53](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge 2 \left\lceil \frac{\mathrm{mode}_{\min}(\overline{G})}{\deg_{\mathrm{avg}}(G)}
\right\rceil,$$
where $f(G)$ is the order of a largest induced forest, $\mathrm{mode}_{\min}(\overline{G})$ is the
smallest most frequent degree of the complement $\overline{G}$, and $\deg_{\mathrm{avg}}(G)$ is the
average degree. The right side grows with the mode, so the claim says that some most frequent
degree of $\overline{G}$ satisfies the bound. The statement assumes at least two vertices, so that
$\deg_{\mathrm{avg}}(G) > 0$.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $05, 07, 08, 09, 16,
18, 28, 39, 49, 57, 59, 68, 79$. Here $f = 7$ and $\deg_{\mathrm{avg}}(G) = 13/5$. The only most
frequent degree of $\overline{G}$ is $8$, so the right side is $2 \lceil 40/13 \rceil = 8$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture53 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let cnt := fun d => (Finset.univ.filter fun v => Gᶜ.degree v = d).card
      let avg := (∑ v, (G.degree v : ℝ)) / Fintype.card α
      ∃ d, (∀ e, cnt e ≤ cnt d) ∧ 2 * ⌈(d : ℝ) / avg⌉ ≤ (G.largestInducedForestSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture53
