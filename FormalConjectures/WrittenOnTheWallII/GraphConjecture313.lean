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
# Written on the Wall II - Conjecture 313

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture313

open SimpleGraph

/--
WOWII [Conjecture 313](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le \mathrm{diam}(G) + |\{v : T(v) = T_{\min}\}|,$$
where $\gamma_t(G)$ is the total domination number, $T(v)$ is the number of triangles at $v$, and
$T_{\min}$ is the smallest $T(v)$.

The claim is false. Stand four ladders with $3$, $5$, $5$ and $3$ squares side by side, add one
diagonal to every square, join the bottom corners of consecutive ladders by an edge, and add a leaf
at each end of the resulting bottom path ($42$ vertices). Here $\gamma_t = 15$ and the diameter is
$12$. The two leaves are the only vertices in no triangle, so the right side is $14$.
-/
@[category research solved, AMS 5]
theorem conjecture313 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let M := Finset.univ.filter fun v => ∀ w, numTrianglesAtVertex G v ≤ numTrianglesAtVertex G w
      G.totalDominationNumber ≤ G.diam + M.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture313
