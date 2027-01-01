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
# Written on the Wall II - Conjecture 157

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (last updated 2 December 2026) lists this conjecture as open. A proof was submitted on
25 November 2026 and has not been reviewed.

Proved unconditionally by Isabella Yin, Amelia Geng, and Youming Liu
([10.5281/zenodo.25465416](https://doi.org/10.5281/zenodo.25465416)): complete 0-`sorry` Lean 4
formalization using only standard axioms `[propext, Classical.choice, Quot.sound]` and verified
against this statement via `lake comparator` across Lean's default kernel, `nanoda`, and `con-ron`.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture157

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/--
WOWII [Conjecture 157](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$,
$$L_s(G) \ge f_1(G) + \sqrt{2 \max \{ |E(R(v))| : v \text{ a center of } G \}},$$
where $L_s(G)$ is the maximum number of leaves of a spanning tree, $f_1(G)$ is the number of
vertices of degree one, $R(v)$ is the set of vertices at distance $\operatorname{rad}(G)$ from
$v$, and $E(R(v))$ is the set of edges with both ends in $R(v)$.

Proved unconditionally by Isabella Yin, Amelia Geng, and Youming Liu via a BFS shortest-path
spanning tree $T$ rooted at a center $v_0$ maximizing $|E(R(v_0))|$: all pendant vertices $P$ and
all non-isolated vertices $U \subseteq R(v_0)$ are disjoint leaves of $T$, and
$2|E(R(v_0))| \le |U|^2$.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000163&version=1",
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000189&version=1"]
theorem conjecture157 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let R (v : α) := Finset.univ.filter fun w => (G.dist v w : ℕ∞) = G.radius
    let maxE := (Finset.univ.filter fun v => G.eccent v = G.radius).sup
      fun v => (internalEdges G (R v)).card
    ((pendantVertices G).card : ℝ) + Real.sqrt (2 * maxE) ≤ Ls G := by
  sorry

end WrittenOnTheWallII.GraphConjecture157
