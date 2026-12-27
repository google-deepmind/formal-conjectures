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
# Written on the Wall II - Conjecture 425e

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of
Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

WOWII 425e gives an upper bound on the independent domination number in terms of the vertices
incident to the fewest triangles and the edges between neighbor dominators.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture425e

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertices incident to the fewest triangles. -/
noncomputable def minTriangleVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v => ∀ w, numTrianglesAtVertex G v ≤ numTrianglesAtVertex G w

/-- The neighbor dominators: vertices whose closed neighborhood contains the closed
neighborhood of some other vertex. -/
noncomputable def neighborDominators (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∃ u, u ≠ v ∧
    insert u (G.neighborSet u) ⊆ insert v (G.neighborSet v)

/--
WOWII Conjecture 425e: for a connected graph $G$ on $n > 3$ vertices,
$$i(G) \le 4 |T_{\min}(G)| + |E(G[D])|,$$
where $i(G)$ is the independent domination number and $D$ is the set of neighbor dominators.

Following the sibling conjecture 425a, $v$ is a neighbor dominator if its closed neighborhood
contains that of some other vertex. Following the register's comment of 30 November 2026 on
conjecture 431a, $|T_{\min}(G)|$ is the number of vertices incident to the fewest triangles.

The conjecture is refuted. Take the square of a $21$-cycle and attach a leaf to a cycle vertex
$s$. The leaf is the only vertex in no triangle, and $s$ is the only neighbor dominator, so the
right-hand side is $4$. Any four closed neighborhoods cover at most $6 + 5 + 5 + 5 = 21$ of the
$22$ vertices, so the independent domination number is at least $5$. [Counterexample
write-up](https://gist.github.com/siddhantdubey/22f22a7a23db5174ee59e32eaa8724aa). The statement
is recorded here in negated form.
-/
@[category research solved, AMS 5]
theorem conjecture425e :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → 3 < Fintype.card V →
        G.indepDominationNumber ≤
          4 * (minTriangleVertices G).card + (internalEdges G (neighborDominators G)).card ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture425e
