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
# Written on the Wall II - Conjecture 303

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture303

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 303](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le \deg_{\mathrm{avg}}(C) + |\{v : \bar\lambda(v) = \bar\lambda_{\max}\}|,$$
where $\gamma_t(G)$ is the total domination number, $C$ is the center of $G$,
$\deg_{\mathrm{avg}}(C)$ is the average degree in $G$ of the vertices of $C$, $\bar\lambda(v)$ is
the independence number of the neighbourhood of $v$ in the complement $\overline{G}$, and
$\bar\lambda_{\max}$ is its largest value.

The claim is false. Take $K_5$, join two of its vertices by a new path of length $3$, and attach a
pendant path with two new vertices at each of these $7$ vertices ($21$ vertices). Here
$\gamma_t = 14$. The center has $7$ vertices with average degree $33/7$, and in the complement the
largest local independence is $5$, attained by $9$ vertices. So the right side is $96/7$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000290&version=1"]
theorem conjecture303 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let M := Finset.univ.filter fun v =>
        ∀ w, indepNeighborsCard Gᶜ w ≤ indepNeighborsCard Gᶜ v
      (G.totalDominationNumber : ℝ) ≤ (∑ v ∈ C, (G.degree v : ℝ)) / C.card + M.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture303
