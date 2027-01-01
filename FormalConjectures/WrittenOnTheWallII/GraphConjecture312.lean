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
# Written on the Wall II - Conjecture 312

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture312

open SimpleGraph

/--
WOWII [Conjecture 312](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices with a vertex of even degree,
$$\gamma_t(G) \le \Delta_{\mathrm{even}}(G) + \alpha(G),$$
where $\gamma_t(G)$ is the total domination number, $\Delta_{\mathrm{even}}(G)$ is the largest even
degree, and $\alpha(G)$ is the independence number.

The claim is false. Take $K_5$ and attach a pendant path with two new vertices at each of its
vertices ($15$ vertices). Here $\gamma_t = 10$, the largest even degree is $2$, and $\alpha = 6$, so
the right side is $8$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000290&version=1"]
theorem conjecture312 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      (∃ v, Even (G.degree v)) →
      G.totalDominationNumber ≤
        (Finset.univ.filter fun v => Even (G.degree v)).sup (fun v => G.degree v) + G.indepNum := by
  sorry

end WrittenOnTheWallII.GraphConjecture312
