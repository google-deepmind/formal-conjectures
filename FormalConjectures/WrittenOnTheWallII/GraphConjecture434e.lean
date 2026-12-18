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
# Written on the Wall II - Conjecture 434e

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture434e

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 434e](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \mathrm{SW}(G^c) - \operatorname{ecc}(C) + 2,$$
where $i(G)$ is the independent domination number (the minimum size of an independent dominating
set), $G^c$ is the complement of $G$, $\mathrm{SW}(H)$ is the Szekeres–Wilf number (the largest
minimum degree of a subgraph of $H$), $C$ is the center of $G$, and $\operatorname{ecc}(C)$ is the
largest distance from a vertex to $C$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000024"]
theorem conjecture434e (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    (G.indepDominationNumber : ℤ) ≤ Gᶜ.szekeresWilfNumber - ecc G G.center + 2 := by
  sorry

end WrittenOnTheWallII.GraphConjecture434e
