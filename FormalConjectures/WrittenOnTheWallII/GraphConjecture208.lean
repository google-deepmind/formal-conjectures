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
# Written on the Wall II - Conjecture 208

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open, with a proof submitted on 20
November 2026 that has not been reviewed. Ehud Tamir's formal proof is registered on Palomar
(PALOMAR-2026-11-28-000056).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture208

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 208](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

Let $G$ be a simple connected graph on $n > 1$ vertices. If
$$\frac{1}{2} \left(1 + \frac{2}{3} |E(\overline{G})|\right) \le \mu(G),$$
then $G$ has a Hamiltonian path. Here $\overline{G}$ is the complement of $G$ and $\mu(G)$ is the
matching number.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000056"]
theorem conjecture208 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hG : (1 + 2 / 3 * (Gᶜ.edgeFinset.card : ℝ)) / 2 ≤ G.matchingNumber) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture208
