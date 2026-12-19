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

Proved using two BFS parent spanning trees rooted at vertices maximizing and minimizing
$\operatorname{dist}_{\mathrm{even}}(v)$: these give
$L_s(G) \ge 2 \max_v \operatorname{dist}_{\mathrm{even}}(v) - n + 1$ and
$L_s(G) \ge n - 2 \min_v \operatorname{dist}_{\mathrm{even}}(v) + 1$, whose average yields
$L_s(G) \ge 1 + \max_v \operatorname{dist}_{\mathrm{even}}(v) -$
$\min_v \operatorname{dist}_{\mathrm{even}}(v)$.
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
-/
@[category research solved, AMS 5]
theorem conjecture169 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
    1 + (maxDistEven : ℝ) - minDistEven ≤ Ls G := by
  intro maxDistEven minDistEven
  obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image (distEven G)) _)
  obtain ⟨w, -, hw⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image (distEven G)) _)
  have h1 : 2 * (maxDistEven : ℝ) - (Fintype.card α : ℝ) + 1 ≤ Ls G := by
    simpa [maxDistEven, ← hu] using two_mul_distEven_sub_card_add_one_le_Ls G h u
  have h2 : (Fintype.card α : ℝ) - 2 * (minDistEven : ℝ) + 1 ≤ Ls G := by
    simpa [minDistEven, ← hw] using card_sub_two_mul_distEven_add_one_le_Ls G h w
  linarith

end WrittenOnTheWallII.GraphConjecture169
