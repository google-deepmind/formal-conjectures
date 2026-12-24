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
# Written on the Wall II - Conjecture 378

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture378

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 378](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \ge c(\langle M \rangle) + \mathrm{dist}_{\mathrm{avg}}(D_2),$$
where $\gamma_t(T)$ is the total domination number, $M$ is the set of vertices of maximum degree,
$c(\langle M \rangle)$ is the number of components of the subgraph induced by $M$, $D_2$ is the set
of vertices of degree $2$, and $\mathrm{dist}_{\mathrm{avg}}(D_2)$ is the average distance to $D_2$
over the vertices outside $D_2$.

Some trees, such as the star on four vertices, have no vertex of degree $2$, and the average
distance to $D_2$ is then undefined. The statement below takes
$\mathrm{dist}_{\mathrm{avg}}(D_2) = 0$ in that case. This is a choice made in the formalization. It
does not affect the refutation, because the tree below has a vertex of degree $2$.

The claim is false. Take a vertex of degree $3$ with two leaves and a path of length $2$ attached
($5$ vertices). Here $\gamma_t = 2$, while $c(\langle M \rangle) = 1$ and
$\mathrm{dist}_{\mathrm{avg}}(D_2) = 3/2$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000290&version=1"]
theorem conjecture378 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
      let D2 := Finset.univ.filter fun v => G.degree v = 2
      let O := Finset.univ.filter fun v => v ∉ D2
      Nat.card (G.induce (M : Set α)).ConnectedComponent +
          (∑ v ∈ O, (sInf {d | ∃ x ∈ D2, G.dist x v = d} : ℝ)) / O.card ≤
        G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture378
