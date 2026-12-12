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
# Written on the Wall II - Conjecture 380

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open, with a proof submitted on 27
November 2026 that has not been reviewed. Ari Gilchrist's formal proof is registered on Palomar
(PALOMAR-2026-11-27-000089).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture380

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 380](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \ge \frac{|D_{\mathrm{even}}(T)|}{\mathrm{ecc}(C) - 1},$$
where $\gamma_t(T)$ is the total domination number, $D_{\mathrm{even}}(T)$ is the set of vertices
of even degree, $C$ is the center of $T$, and $\mathrm{ecc}(C)$ is the largest distance from a
vertex outside $C$ to $C$.

When $\mathrm{ecc}(C) \le 1$ (stars and double stars), the denominator is $0$ or negative, so the
right side is $0$ or negative and the bound holds trivially.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000089"]
theorem conjecture380 (T : SimpleGraph α) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 < Fintype.card α) :
    let Deven := Finset.univ.filter fun v => Even (T.degree v)
    (Deven.card : ℝ) / ((ecc T T.center : ℝ) - 1) ≤ T.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture380
