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
# Written on the Wall II - Conjecture 395a

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open, with a counterexample
submitted on 28 November 2026 that has not been reviewed.

*Variant reference:*
[DGHPV2011] E. DeLaViña, W. Goddard, M. A. Henning, R. Pepper and E. R. Vaughan,
[*Bounds on the $k$-domination number of a graph*](https://doi.org/10.1016/j.aml.2011.01.013),
Appl. Math. Lett. 24 (2011) 996–998.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture395a

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 395a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le |M| + \mu(G[V - A_\delta]) + \mu(G[N(A_2)]),$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$), $M$ is the set of vertices whose degree is
the smallest mode of the degree sequence, $\mu(H)$ is the matching number of $H$, $A_\delta$ is the
set of vertices of minimum degree, $A_2$ is the set of vertices of degree 2, and $N(S)$ is the set
of vertices adjacent to a vertex of $S$.
-/
@[category research open, AMS 5]
theorem conjecture395a (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    let f : ℕ → ℕ := fun d => (Finset.univ.filter fun v => G.degree v = d).card
    let M := Finset.univ.filter fun v => ∀ u, f (G.degree u) ≤ f (G.degree v) ∧
      (f (G.degree u) = f (G.degree v) → G.degree v ≤ G.degree u)
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      M.card + (G.induce (↑Adᶜ : Set α)).matchingNumber +
        (G.induce (↑(N A2) : Set α)).matchingNumber := by
  sorry

/--
WOWII Conjecture 395a holds when every vertex has degree at least $3$, without the connectivity and
order hypotheses. This is a corollary of the matching bound $\gamma_2(G) \le \mu(G)$, which is
Theorem 3 of [DGHPV2011] with $k = 2$. A maximum matching of $G$ has at most $|A_\delta|$ edges
that meet $A_\delta$, so $\mu(G) \le \mu(G[V - A_\delta]) + |A_\delta|$. Finally
$|A_\delta| \le |M|$, because $A_\delta$ is a degree class and $M$ is a largest one.
-/
@[category research solved, AMS 5]
theorem conjecture395a.variants.three_le_minDegree (G : SimpleGraph α) [DecidableRel G.Adj]
    (hδ : 3 ≤ G.minDegree) :
    let f : ℕ → ℕ := fun d => (Finset.univ.filter fun v => G.degree v = d).card
    let M := Finset.univ.filter fun v => ∀ u, f (G.degree u) ≤ f (G.degree v) ∧
      (f (G.degree u) = f (G.degree v) → G.degree v ≤ G.degree u)
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      M.card + (G.induce (↑Adᶜ : Set α)).matchingNumber +
        (G.induce (↑(N A2) : Set α)).matchingNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture395a
