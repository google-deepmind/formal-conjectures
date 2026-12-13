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
# Written on the Wall II - Conjecture 190

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open. It notes related results of
Mafuta (2-connected hBcfree graphs with $\delta \ge L_s/2$ are Hamiltonian) and Mukwembi (claw-free
graphs with $\delta > (L_s + 1)/2$ are Hamiltonian).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture190

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 190](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

Let $G$ be a simple connected graph on $n > 1$ vertices. If
$$\frac{L_s(G) + 1}{2} \le \sigma(G),$$
then $G$ has a Hamiltonian path. Here $L_s(G)$ is the largest number of leaves of a spanning tree
of $G$ and $\sigma(G)$ is the second smallest degree.

Solved. Complete proof: https://doi.org/10.5281/zenodo.25140112
Argument: Alon (1990) + Duchet-Meyniel for $s \ge 6$, dead-leaf potentials,
Jung (1978) / Hoa (1995); $s = 3, 4, 5$ by exhaustive nauty-geng enumeration.
Lean 4 formalisation in progress (0 sorry).
-/
@[category research solved, AMS 5]
theorem conjecture190 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hG : (G.Ls + 1) / 2 ≤ G.secondSmallestDegree) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture190
