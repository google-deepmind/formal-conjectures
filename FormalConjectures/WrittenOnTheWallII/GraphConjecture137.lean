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
# Written on the Wall II - Conjecture 137

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open, with a proof submitted on 24
November 2026 that has not been reviewed.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture137

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 137](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$,
$$\mathrm{path}(G) \ge \frac{4}{p(\overline{G})},$$
where $\mathrm{path}(G)$ is the number of vertices of a largest induced path of $G$ and
$p(\overline{G})$ is the path covering number of the complement of $G$.

The statement assumes $n \ge 2$: for the one-vertex graph both sides are $1$ and $4$.

Proved: if $p(\overline{G}) \ge 2$, connectivity and $n \ge 2$ give an edge in $G$, so
$\mathrm{path}(G) \ge 2 \ge 4 / p(\overline{G})$; if $p(\overline{G}) = 1$, then $\overline{G}$
has a Hamiltonian path and is connected, so by Seinsche's theorem on $P_4$-free graphs
(D. Seinsche, *On a property of the class of $n$-colorable graphs*, J. Combin. Theory Ser. B 16
(1974), 191–193) $G$ cannot be both connected and $P_4$-free on $n \ge 2$ vertices, forcing
$\mathrm{path}(G) \ge 4$. Verified in Lean 4 without `sorry` at
[amos-labs/wowii-137-proof](https://github.com/amos-labs/wowii-137-proof/blob/7cf4768901e8d413638beaf80999a5d00e273ad3/Solution.lean).
-/
@[category research solved, AMS 5]
theorem conjecture137 [Nontrivial α] (G : SimpleGraph α) (h : G.Connected) :
    (4 : ℝ) / Gᶜ.pathCoverNumber ≤ G.path := by
  sorry

end WrittenOnTheWallII.GraphConjecture137
