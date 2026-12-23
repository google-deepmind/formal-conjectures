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
# Triangle-free penny graphs

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Penny_graph)
-/

@[expose] public section

open SimpleGraph
open scoped EuclideanGeometry

namespace PennyGraph

/--
**Swanepoel's conjecture.** Let $X$ be a set of $n$ points in the plane with any two distinct points
at distance at least $1$. If the graph on $X$ joining points at distance exactly $1$ is
triangle-free, then it has at most $\lfloor 2n - 2\sqrt{n} \rfloor$ edges.
-/
@[category research open, AMS 5 52]
theorem swanepoel_conjecture (X : Finset ℝ²)
    (hX : (X : Set ℝ²).Pairwise (fun x y ↦ 1 ≤ dist x y))
    (htri : (UnitDistancePlaneGraph (X : Set ℝ²)).CliqueFree 3) :
    (UnitDistancePlaneGraph (X : Set ℝ²)).edgeSet.ncard ≤
      ⌊2 * (X.card : ℝ) - 2 * √(X.card : ℝ)⌋₊ := by
  sorry

end PennyGraph
