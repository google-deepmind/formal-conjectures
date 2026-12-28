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
# Written on the Wall II - Conjecture 298

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open; it has since been proved, see
`conjecture298`. Earlier results: it holds when the minimum
degree is at least 3, and for trees it is the theorem of Desormeaux, Haynes and Henning that
$\gamma_t \le A + 1$. Jakovac proved $\gamma_t \le A + 1$ for minimum degree 2 (arXiv:2609.10795),
which settles the hBcfree graphs of minimum degree 2.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture298

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/--
WOWII [Conjecture 298](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le A(G) + \chi_{C_4}(G),$$
where $\gamma_t(G)$ is the total domination number, $A(G)$ is the annihilation number, and
$\chi_{C_4}(G)$ is $1$ if $G$ contains no $4$-cycle (induced or not) and $0$ otherwise.

The conjecture holds: boeingchoco gave a Lean proof, registered as
[PALOMAR-2026-12-16-000015](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000015).
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000015"]
theorem conjecture298 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    G.totalDominationNumber ≤ G.annihilationNumber +
      if ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a then 0 else 1 := by
  sorry

end WrittenOnTheWallII.GraphConjecture298
