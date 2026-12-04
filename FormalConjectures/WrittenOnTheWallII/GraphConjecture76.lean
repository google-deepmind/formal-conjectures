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
# Written on the Wall II - Conjecture 76

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj76)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture76

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/--
WOWII [Conjecture 76](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj76):

For a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \frac{\operatorname{freq}(T_{\max})}{\lfloor \deg_{\mathrm{avg}}(G) \rfloor},$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $T(v)$ is the number of
triangles containing $v$, $\operatorname{freq}(T_{\max})$ is the number of vertices $v$ with
$T(v) = \max_w T(w)$, and $\deg_{\mathrm{avg}}(G)$ is the average degree.

The graph has at least two vertices, so the floor of the average degree is positive.
-/
@[category research open, AMS 5]
theorem conjecture76 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let tMax := (Finset.univ.image (numTrianglesAtVertex G)).max' (by simp)
    let freqTMax := (Finset.univ.filter fun v => numTrianglesAtVertex G v = tMax).card
    let degAvg : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card α
    (freqTMax : ℝ) / ⌊degAvg⌋ ≤ largestInducedTreeSize G := by
  sorry

end WrittenOnTheWallII.GraphConjecture76
