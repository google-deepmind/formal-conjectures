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
# Written on the Wall II - Conjecture 392e

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The [WOWII register](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
marks Conjecture 392e as closed by counterexample (comment of 14 December 2026), crediting Yuval
Dobzinski's AI-assisted $(9k + 2)$-vertex family of counterexamples ($k \ge 2$, submitted 28
November 2026).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture392e

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/--
WOWII [Conjecture 392e](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + |A_d|,$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$),
$\mu(H)$ is the matching number of $H$, $N(S)$ is the set of
vertices adjacent to a vertex of $S$, $A_2$ is the set of vertices of degree two, and $A_d$ is the
set of vertices of minimum degree.

The claim is false. In the
[WOWII register](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
(comment of 14 December 2026), Conjecture 392e is marked closed by counterexample, crediting
Yuval Dobzinski's AI-assisted $(9k + 2)$-vertex family of counterexamples for $k \ge 2$
(submitted 28 November 2026), which satisfies $\gamma_2(G) = 5k + 1$, $\mu(G) = 4k + 1$,
$\mu(G[N(A_2)]) = 0$, and $|A_d| = 1$.

In particular, the $k = 2$ (two-block) case on 20 vertices, with hub `18`, leaf `19`, and edge set
`0-1 0-2 0-5 1-3 1-4 2-3 2-4 3-5 4-6 5-7 6-8 7-8 8-18 9-10 9-11 9-14 10-12 10-13 11-12 11-13 12-14 13-15 14-16 15-17 16-17 17-18 18-19`,
has $\gamma_2(G) = 11 > 9 + 0 + 1 = 10$.
-/
@[category research solved, AMS 5]
theorem conjecture392e :
    ¬ ∀ {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α),
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + Ad.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture392e
