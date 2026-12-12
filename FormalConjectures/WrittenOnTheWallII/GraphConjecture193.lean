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
# Written on the Wall II - Conjecture 193

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture193

open SimpleGraph

/--
WOWII [Conjecture 193](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$$1 + \Sigma(\overline{G}) \le |\{v : \lambda(v) = \lambda_{\max}(G)\}|,$$
where $\Sigma(\overline{G})$ is the second largest entry of the degree sequence of the complement,
$\lambda(v)$ is the independence number of the subgraph induced by the neighbours of $v$, and
$\lambda_{\max}(G)$ is its largest value.

The claim is false. Take two copies of the $8$-cycle $u_0 \dots u_7$ with the chords $u_1 u_7$ and
$u_3 u_5$. Join the two copies of $u_0$ by a path of length $2$, and do the same for the two copies
of $u_4$ ($18$ vertices). This graph has no Hamiltonian path. Every vertex has $\lambda(v) = 2$, so
the right side is $18$, and $\Sigma(\overline{G}) = 15$.
-/
@[category research solved, AMS 5]
theorem conjecture193 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G w ≤ indepNeighborsCard G v
      1 + (degreeSequence Gᶜ).getD (Fintype.card α - 2) 0 ≤ M.card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture193
