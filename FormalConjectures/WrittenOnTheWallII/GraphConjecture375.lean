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
# Written on the Wall II - Conjecture 375

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture375

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 375](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \ge \mathrm{ecc}(B) + \text{lower median}(T),$$
where $\gamma_t(T)$ is the total domination number, $B$ is the periphery (the vertices of maximum
eccentricity), $\mathrm{ecc}(B)$ is the largest distance from a vertex outside $B$ to $B$, and the
lower median is the entry $d_{\lceil n/2 \rceil}$ of the degree sequence $d_1 \le \dots \le d_n$.

The claim is false already for the path $P_5$. Here $\gamma_t(P_5) = 3$, while
$\mathrm{ecc}(B) = 2$ and the lower median degree is $2$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000290&version=1"]
theorem conjecture375 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      eccB + (degreeSequence G).getD ((Fintype.card α - 1) / 2) 0 ≤ G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture375
