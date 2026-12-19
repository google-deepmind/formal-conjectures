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
# Written on the Wall II - Conjecture 235

*References:*
- [Ermelinda DeLaVina, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
- [HY14] M. A. Henning and A. Yeo, [A new lower bound for the total domination number in graphs
  proving a Graffiti.pc Conjecture](https://doi.org/10.1016/j.dam.2014.03.013), Discrete Applied
  Mathematics 173 (2014), 45-52.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture235

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

open scoped Classical in
/--
For a finite connected graph with at least two vertices, the total domination
number is at least two thirds of the eccentricity of its periphery, plus one if the graph
is bipartite.

This is solved. Write $e$ for the eccentricity of the periphery. [HY14] proves
$\gamma_t \ge (3e + 2)/4$, which gives the bound for nonbipartite graphs and for bipartite graphs
with $e \ge 6$. For bipartite graphs with $e \in \{1, 3, 4, 5\}$ the bound follows by rounding
up, and for $e = 0$ from $\gamma_t \ge 2$. For bipartite graphs with $e = 2$ one checks that
$\gamma_t = 2$ is impossible: a total dominating pair is an edge whose endpoints are each adjacent
to the whole opposite part, which forces $e \le 1$.
-/
@[category research solved, AMS 5]
theorem conjecture235 (G : SimpleGraph V) (hG : G.Connected) :
    (2 / 3 : ℝ) * G.eccSet G.maxEccentricityVertices +
      (if G.IsBipartite then 1 else 0) ≤ (G.totalDominationNumber : ℝ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture235
