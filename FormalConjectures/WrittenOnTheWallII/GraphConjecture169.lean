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
# Written on the Wall II - Conjecture 169

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (last updated 2 December 2026) lists this conjecture as open. A proof was submitted on
25 November 2026 and has not been reviewed.

Proved unconditionally by Wen Xia, Yingshi Gu, and Youming Liu
([10.5281/zenodo.25434826](https://doi.org/10.5281/zenodo.25434826)): complete 0-`sorry` Lean 4
formalization using only standard axioms `[propext, Classical.choice, Quot.sound]` and verified
against this statement via `lake comparator` across Lean's default kernel, `nanoda`, and `con-ron`.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture169

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/--
WOWII [Conjecture 169](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$,
$$L_s(G) \ge 1 + \max_v \operatorname{dist}_{\mathrm{even}}(v) - \min_v \operatorname{dist}_{\mathrm{even}}(v),$$
where $L_s(G)$ is the maximum number of leaves of a spanning tree and
$\operatorname{dist}_{\mathrm{even}}(v)$ is the number of vertices at even distance from $v$.

The graph has at least two vertices. On $K_1$ the inequality reads $0 \ge 1$.

Proved unconditionally by Wen Xia, Yingshi Gu, and Youming Liu by averaging an odd-layer BFS
connected dominating set bound ($L_s(G) \ge 1 + 2|E_v| - n$) at a maximizer $v$ with an even-layer
BFS connected dominating set bound ($L_s(G) \ge 1 + n - 2|E_u|$) at a minimizer $u$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000052&version=1"]
theorem conjecture169 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
    1 + (maxDistEven : ℝ) - minDistEven ≤ Ls G := by
  sorry

end WrittenOnTheWallII.GraphConjecture169
