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
# Written on the Wall II - Conjecture 111

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (last updated 2 December 2026) lists this conjecture as open. A proof was submitted on
2 December 2026 and has not been reviewed. It has since been formalized unconditionally in Lean 4
via the linked Palomar entry.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture111

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/--
WOWII [Conjecture 111](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$,
$$\alpha(G) \le \left\lceil 1 + |\overline{N}(S)| \cdot (l_{\mathrm{avg}}(G) - 1) \right\rceil,$$
where $\alpha(G)$ is the independence number, $S$ is the set of vertices of maximum degree
in the complement $\overline{G}$, $\overline{N}(S)$ is the set of vertices adjacent in
$\overline{G}$ to a vertex of $S$, and $l_{\mathrm{avg}}(G)$ is the average over $v$ of the
independence number of the subgraph of $G$ induced by the neighbourhood of $v$.

Proved in Lean 4 in
[Waleed's Palomar proof](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000189&version=1).
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000189&version=1"]
theorem conjecture111 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let S := Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.maxDegree
    let NS := Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w
    (G.indepNum : ℤ) ≤ ⌈1 + (NS.card : ℝ) * (l G - 1)⌉ := by
  sorry

end WrittenOnTheWallII.GraphConjecture111
