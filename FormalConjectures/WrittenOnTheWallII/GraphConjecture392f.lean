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

*Variant reference:*
[DGHPV2011] E. DeLaViña, W. Goddard, M. A. Henning, R. Pepper and E. R. Vaughan,
[*Bounds on the $k$-domination number of a graph*](https://doi.org/10.1016/j.aml.2011.01.013),
Appl. Math. Lett. 24 (2011) 996–998.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture392f

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/--
WOWII [Conjecture 392f](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + |\{v : |N(v) \cap N(A)| = 1\}|,$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$),
$\mu(H)$ is the matching number of $H$, $N(S)$ is the set of
vertices adjacent to a vertex of $S$, $A_2$ is the set of vertices of degree two, and $A$ is the
set of vertices of minimum degree.
-/
@[category research open, AMS 5]
theorem conjecture392f (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    let X := Finset.univ.filter fun v => (G.neighborFinset v ∩ N Ad).card = 1
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + X.card := by
  sorry

/--
WOWII Conjecture 392f holds when every vertex has degree at least $3$, without the connectivity and
order hypotheses. Theorem 3 of [DGHPV2011] with $k = 2$ gives $\gamma_2(G) \le \mu(G)$ in this
case, and the other two terms on the right side are non-negative.
-/
@[category research solved, AMS 5]
theorem conjecture392f.variants.three_le_minDegree (G : SimpleGraph α) [DecidableRel G.Adj]
    (hδ : 3 ≤ G.minDegree) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    let X := Finset.univ.filter fun v => (G.neighborFinset v ∩ N Ad).card = 1
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + X.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture392f
