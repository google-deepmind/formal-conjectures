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
# Written on the Wall II - Conjecture 434b

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open, with a proof submitted on 4
December 2026 that has not been reviewed. Kaan Basmacı proved it in a preprint with a standalone
Lean 4 proof:
[doi:10.5281/zenodo.24861679](https://doi.org/10.5281/zenodo.24861679).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture434b

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/--
WOWII [Conjecture 434b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \delta(G[M]) + 1 + \mathrm{SW}(G^c),$$
where $i(G)$ is the independent domination number (the minimum size of an independent dominating
set), $M$ is the set of vertices of maximum degree, $\delta(H)$ is the minimum degree of $H$, $G^c$
is the complement of $G$, and $\mathrm{SW}(H)$ is the Szekeres–Wilf number (the largest minimum
degree of a subgraph of $H$).
-/
@[category research solved, AMS 5]
theorem conjecture434b.parts.i (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
    G.indepDominationNumber ≤
      (G.induce (↑M : Set α)).minDegree + 1 + Gᶜ.szekeresWilfNumber := by
  sorry

open scoped Classical in
/--
WOWII [Conjecture 434b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), second part:
if $G$ also has diameter greater than $2$, then
$$i(G) \le \delta(G[M]) + \mathrm{SW}(G^c).$$
-/
@[category research solved, AMS 5]
theorem conjecture434b.parts.ii (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) (hd : 2 < G.diam) :
    let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
    G.indepDominationNumber ≤
      (G.induce (↑M : Set α)).minDegree + Gᶜ.szekeresWilfNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture434b
