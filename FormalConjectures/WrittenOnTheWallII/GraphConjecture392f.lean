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
# Written on the Wall II - Conjecture 392f

*References:*
- [E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
- Scott Brown, [Disproof of Written on the Wall II Conjecture 392f](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000177) (2026)

While the minimum-degree-at-least-2 case holds
([PALOMAR-2026-12-12-000003](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000003)),
the full conjecture is false for connected graphs of minimum degree 1: Scott Brown disproved it
with an explicit 33-vertex, 44-edge counterexample
([PALOMAR-2026-12-25-000177](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000177)).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture392f

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 392f](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + |\{v : |N(v) \cap N(A)| = 1\}|,$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$),
$\mu(H)$ is the matching number of $H$, $N(S)$ is the set of
vertices adjacent to a vertex of $S$, $A_2$ is the set of vertices of degree two, and $A$ is the
set of vertices of minimum degree.

This claim is false for minimum degree 1: Scott Brown constructed a connected 33-vertex, 44-edge
counterexample $G_{33}$ with $\gamma_2(G_{33}) = 18$, $\mu(G_{33}) = 15$,
$\mu(G_{33}[N(A_2)]) = 0$, and $|X| = 2$, giving $18 > 15 + 0 + 2 = 17$
([PALOMAR-2026-12-25-000177](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000177)).
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000177"]
theorem conjecture392f :
    ¬ (∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
        G.Connected → 2 < Fintype.card α →
        let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
        let A2 := Finset.univ.filter fun v => G.degree v = 2
        let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
        let X := Finset.univ.filter fun v => (G.neighborFinset v ∩ N Ad).card = 1
        (G.kDominationNumber 2 : ℝ) ≤
          G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + X.card) := by
  sorry

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/--
WOWII [Conjecture 392f](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
for graphs of minimum degree at least 2:

For any finite simple graph $G$ with $\delta(G) \ge 2$,
$$\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + |\{v : |N(v) \cap N(A)| = 1\}|.$$
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000003"]
theorem conjecture392f.variants.minDegree_ge_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (hδ : 2 ≤ G.minDegree) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    let X := Finset.univ.filter fun v => (G.neighborFinset v ∩ N Ad).card = 1
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + X.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture392f
