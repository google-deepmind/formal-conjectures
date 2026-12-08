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
# Written on the Wall II - Conjecture 448a

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open. Kaan Basmacı proved it in a
preprint with a standalone Lean 4 proof:
[doi:10.5281/zenodo.24874590](https://doi.org/10.5281/zenodo.24874590).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture448a

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 448a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 3$ vertices,
$$\alpha_2(G) \le |H_{n/2}| + |E(G[V - H_{n/2}])| + p(G),$$
where $\alpha_2(G)$ is the 2-independence number (the largest size of a vertex set that induces a
subgraph of maximum degree at most one), $H_{n/2}$ is the set of vertices of degree greater than
$n/2$, and $p(G)$ is the path covering number.
-/
@[category research solved, AMS 5]
theorem conjecture448a (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let H := Finset.univ.filter fun v => Fintype.card α < 2 * G.degree v
    G.alphaTwo ≤ H.card + (internalEdges G Hᶜ).card + G.pathCoverNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture448a
