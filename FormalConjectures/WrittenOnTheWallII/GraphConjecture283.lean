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
# Written on the Wall II - Conjecture 283

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture283

open SimpleGraph

/--
WOWII [Conjecture 283](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le |N(A)| + \mu(G),$$
where $\gamma_t(G)$ is the total domination number, $A$ is the set of vertices of minimum degree,
$N(A)$ is the set of vertices adjacent to a vertex of $A$, and $\mu(G)$ is the matching number.

The claim is false. Take the path $p_0 \dots p_8$, join a $5$-cycle by an edge to each of $p_0$,
$p_2$, $p_4$, $p_6$ and $p_8$, and add a leaf at $p_4$ ($35$ vertices). The leaf is the only vertex
of minimum degree, so $|A| = |N(A)| = 1$. Here $\mu = 15$ and $\gamma_t = 17$, while the right side
is $16$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000290&version=1"]
theorem conjecture283 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      (G.totalDominationNumber : ℝ) ≤ NA.card + G.matchingNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture283
