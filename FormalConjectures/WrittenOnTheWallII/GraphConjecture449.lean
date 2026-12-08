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
# Written on the Wall II - Conjecture 449

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open. Kaan Basmacı proved it in a
preprint with a standalone Lean 4 proof:
[doi:10.5281/zenodo.24874590](https://doi.org/10.5281/zenodo.24874590).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture449

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 449](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 3$ vertices,
$$\alpha_2(G) \le |V \setminus H_3| + \left\lceil \frac{|E(G[H_3])| - 1}{2} \right\rceil,$$
where $\alpha_2(G)$ is the 2-independence number (the largest size of a vertex set that induces a
subgraph of maximum degree at most one) and $H_3$ is the set of vertices of degree at least 3.
-/
@[category research solved, AMS 5]
theorem conjecture449 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let H₃ := Finset.univ.filter fun v => 3 ≤ G.degree v
    (G.alphaTwo : ℤ) ≤ H₃ᶜ.card + ⌈(((internalEdges G H₃).card : ℝ) - 1) / 2⌉ := by
  sorry

end WrittenOnTheWallII.GraphConjecture449
