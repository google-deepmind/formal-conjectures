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
# Written on the Wall II - Conjecture 210

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture210

open SimpleGraph

/--
WOWII [Conjecture 210](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$$\tfrac{2}{3} \, \text{lower median}(\overline{G}) \le \lambda_{\min}(\overline{G}),$$
where the lower median is the entry $d_{\lceil n/2 \rceil}$ of the degree sequence
$d_1 \le \dots \le d_n$ of the complement $\overline{G}$, and $\lambda_{\min}(\overline{G})$ is the
smallest independence number of the subgraph of $\overline{G}$ induced by the neighbours of a
vertex. The statement writes the condition as a bound for every vertex.

The claim is false. Take $K_6$ and a new vertex $c$ adjacent to four of its vertices, and attach to
$c$ a leaf and a path with two new vertices ($10$ vertices). Three branches meet at $c$, so there is
no Hamiltonian path. The lower median degree of the complement is $3$ and
$\lambda_{\min}(\overline{G}) = 2$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000111"]
theorem conjecture210 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      (∀ v, (2 / 3 : ℝ) * (degreeSequence Gᶜ).getD ((Fintype.card α - 1) / 2) 0 ≤
          indepNeighborsCard Gᶜ v) →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture210
