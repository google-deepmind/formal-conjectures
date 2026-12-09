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
# Written on the Wall II - Conjecture 392d

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open. Rithin Nagaraj proved it in a
preprint with a Lean 4 proof (Mathlib):
[doi:10.5281/zenodo.24863696](https://doi.org/10.5281/zenodo.24863696).
Zixuan He gave an earlier proof, without Lean:
[doi:10.5281/zenodo.24670163](https://doi.org/10.5281/zenodo.24670163).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture392d

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/--
WOWII [Conjecture 392d](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le \mu(G) + \mu(G[V - N(N(P))]) + |A_d|,$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$),
$\mu(H)$ is the matching number of $H$, $N(S)$ is the set of
vertices adjacent to a vertex of $S$, $P$ is the set of pendant vertices, and $A_d$ is the set of
vertices of minimum degree.
-/
@[category research solved, AMS 5]
theorem conjecture392d (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    let P := Finset.univ.filter fun v => G.degree v = 1
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N (N P))ᶜ : Set α)).matchingNumber + Ad.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture392d
