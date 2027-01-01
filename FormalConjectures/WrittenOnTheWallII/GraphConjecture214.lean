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
# Written on the Wall II - Conjecture 214

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture214

open SimpleGraph

/--
WOWII [Conjecture 214](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if $3
\gamma_2(\overline{G}) \le |M|$, where $\gamma_2(\overline{G})$ is the $2$-domination number of the
complement, $M = \{v : \lambda(v) = \lambda_{\max}(G)\}$, $\lambda(v)$ is the independence number of
the subgraph induced by the neighbours of $v$, and $\lambda_{\max}(G)$ is its largest value.

The claim is false. Take a triangle and attach a path with three new vertices at each of its
vertices ($12$ vertices). Every Hamiltonian path would have to contain all three attached paths,
which is impossible. Here $\lambda_{\max} = 2$ is attained by $9$ vertices, and
$\gamma_2(\overline{G}) = 3$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000111"]
theorem conjecture214 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G w ≤ indepNeighborsCard G v
      3 * Gᶜ.kDominationNumber 2 ≤ M.card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture214
