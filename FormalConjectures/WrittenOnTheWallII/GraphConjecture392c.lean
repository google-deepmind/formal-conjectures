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
# Written on the Wall II - Conjecture 392c

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj392c)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture392c

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/--
WOWII [Conjecture 392c](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj392c):

For a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le \mu(G[V - A_d]) + |A_d| + \kappa_v(G),$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$),
$\mu(H)$ is the matching number of $H$, $A_d$ is the set of
vertices of minimum degree and $\kappa_v(G)$ is the number of cut vertices.
-/
@[category research open, AMS 5]
theorem conjecture392c (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let K := Finset.univ.filter fun v => ¬ (G.induce ({v}ᶜ : Set α)).Connected
    (G.kDominationNumber 2 : ℝ) ≤
      (G.induce (↑Adᶜ : Set α)).matchingNumber + Ad.card + K.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture392c
