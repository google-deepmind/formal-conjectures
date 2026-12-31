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
# Written on the Wall II - Conjecture 300

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture300

open SimpleGraph

/--
WOWII [Conjecture 300](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le \frac{1}{2} \left(n + |\{v : \bar\lambda(v) = \bar\lambda_{\min}\}|\right),$$
where $\gamma_t(G)$ is the total domination number, $\bar\lambda(v)$ is the independence number of
the neighbourhood of $v$ in the complement $\overline{G}$, and $\bar\lambda_{\min}$ is its smallest
value.

The claim is false. Take $K_4$ with a leaf and attach a pendant path with two new vertices at each
of its $5$ vertices ($15$ vertices). Here $\gamma_t = 10$. In the complement the smallest local
independence is $2$, attained by $4$ vertices, so the right side is $19/2$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000290&version=1"]
theorem conjecture300 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let M := Finset.univ.filter fun v =>
        ∀ w, indepNeighborsCard Gᶜ v ≤ indepNeighborsCard Gᶜ w
      (G.totalDominationNumber : ℝ) ≤ (Fintype.card α + M.card) / 2 := by
  sorry

end WrittenOnTheWallII.GraphConjecture300
