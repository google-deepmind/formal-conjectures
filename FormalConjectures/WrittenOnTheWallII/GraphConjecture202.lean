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
# Written on the Wall II - Conjecture 202

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture202

open SimpleGraph

/--
WOWII [Conjecture 202](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$\lambda_{\max}(G) \le \kappa(G)$, where $\lambda(v)$ is the independence number of the subgraph
induced by the neighbours of $v$, and $\lambda_{\max}(G)$ is its largest value, and $\kappa(G)$ is
the vertex connectivity.

The claim is false. Take two copies of the $8$-cycle $u_0 \dots u_7$ with the chords $u_1 u_7$ and
$u_3 u_5$. Join the two copies of $u_0$ by a path of length $2$, and do the same for the two copies
of $u_4$ ($18$ vertices). This graph has no Hamiltonian path. Here $\lambda_{\max} = 2 = \kappa$.

An unconditional pure-Mathlib Lean 4 proof (verified against Lean 4.35.0, NanoDa, and `con-ron`
with `lake comparator`) is available in
`https://github.com/Magicalliuning/wowii-202-hamiltonian-counterexample-lean`
(commit `61ef15a2568f226e72ab374890bff54fe0493263`).
-/
@[category research solved, AMS 5]
theorem conjecture202 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      Finset.univ.sup (fun v => indepNeighborsCard G v) ≤ G.vertexConnectivity →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture202
