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
# Written on the Wall II - Conjecture 336

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture336

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 336](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \le \mathrm{isolates}(\langle S \rangle) + \gamma(T) + |E_B(T)|,$$
where $\gamma_t(T)$ and $\gamma(T)$ are the total domination and domination numbers, $S$ is the set
of support vertices (the vertices adjacent to a leaf), $\mathrm{isolates}(\langle S \rangle)$ is the
number of vertices of $S$ with no neighbour in $S$, and $E_B(T)$ is the set of edges whose two ends
have the same degree.

The claim is false. Take a vertex $r$ with three neighbours $a$, $b$, $c$. Give $a$ a neighbour $x$
with two further neighbours $y_1$, $y_2$, and join each $y_i$ to a vertex $z_i$ that carries two
leaves. Give each of $b$ and $c$ a neighbour $s$ that carries a leaf and a pendant path of length
$2$ ($21$ vertices). Here $\gamma_t = 10$, while $\mathrm{isolates}(\langle S \rangle) = 2$,
$\gamma = 7$ and no edge joins two vertices of the same degree, so the right side is $9$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000290&version=1"]
theorem conjecture336 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let S := Finset.univ.filter fun v => ∃ u, G.Adj v u ∧ G.degree u = 1
      let EB := G.edgeFinset.filter fun e => ∀ u ∈ e, ∀ v ∈ e, G.degree u = G.degree v
      G.totalDominationNumber ≤
        (S.filter fun v => ∀ u ∈ S, ¬ G.Adj v u).card + G.dominationNumber + EB.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture336
