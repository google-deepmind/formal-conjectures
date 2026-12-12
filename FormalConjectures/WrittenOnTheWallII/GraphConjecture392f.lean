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

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

While `conjecture392f.variants.minDegree_ge_two` holds for all graphs with $\delta(G) \ge 2$, the
general conjecture is false for $\delta(G) = 1$: Luke Ivers (2026) gave a Lean 4.36.0-verified
31-vertex, 44-edge counterexample (and an infinite family on $9m + 4$ vertices with violation
$m - 2 \to \infty$), archived at https://doi.org/10.5281/zenodo.25135516.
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

The claim is false for $\delta(G) = 1$, showing that the $\delta(G) \ge 2$ condition in
`conjecture392f.variants.minDegree_ge_two` is sharp. A 31-vertex, 44-edge connected counterexample
has two pendant leaves $\{0, 1\}$ on support vertices $\{2, 3\}$ and $3$ disjoint copies of a
9-vertex gadget $C_9$ ($K_{3,3} - e$ plus two degree-2 vertices joined to a hub $z_j$) with each
$z_j$ adjacent to both $2$ and $3$; this gives $|X| = 2$, $\mu(G[N(A_2)]) = 0$, $\mu(G) = 14$, and
$\gamma_2(G) = 17 > 16$. Using $m \ge 3$ copies gives an infinite family on $9m + 4$ vertices with
violation $m - 2 \to \infty$.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at "https://doi.org/10.5281/zenodo.25135516"]
theorem conjecture392f :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
      let A2 := Finset.univ.filter fun v => G.degree v = 2
      let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
      let X := Finset.univ.filter fun v => (G.neighborFinset v ∩ N Ad).card = 1
      (G.kDominationNumber 2 : ℝ) ≤
        G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + X.card := by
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
