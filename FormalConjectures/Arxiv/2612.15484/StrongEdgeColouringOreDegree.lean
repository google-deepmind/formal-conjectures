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
# Strong edge colouring of bipartite graphs with bounded Ore-degree

The strong chromatic index $\chi'_s(G)$ of a graph $G$ is the least number of colours in a
strong edge colouring, in which any two edges at distance at most two receive distinct colours.
The Ore-degree of $G$ is
$\theta(G) = \max_{uv \in E(G)} (d_G(u) + d_G(v))$. Adnan and Wang conjecture that every
bipartite graph satisfies $\chi'_s(G) \le \lfloor \theta(G)^2 / 4 \rfloor$; they prove the
bound fractionally, asymptotically, and for bipartite graphs of Ore-degree at most $6$.

*Reference:* [arxiv/2612.15484](https://arxiv.org/abs/2612.15484)
**Strong edge coloring of bipartite graphs with restricted Ore-degree**
by *Eshal Adnan, Runze Wang*
-/

@[expose] public section

namespace Arxiv.«2612.15484»

/-- The Ore-degree of a finite simple graph `G`: the maximum of $d_G(u) + d_G(v)$ over all
edges $uv$ of `G`, with value `0` if `G` has no edges. -/
noncomputable def oreDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  sSup {m : ℕ | ∃ u v : V, G.Adj u v ∧ m = G.degree u + G.degree v}

/-- **Conjecture 1.1 of [AW26]**: every bipartite graph $G$ satisfies
$\chi'_s(G) \le \lfloor \theta(G)^2 / 4 \rfloor$, where $\theta(G)$ is the Ore-degree of $G$. -/
@[category research open, AMS 5]
theorem strongChromaticIndex_le_oreDegree_sq_div_four
    (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsBipartite) :
    G.strongChromaticIndex ≤ oreDegree G ^ 2 / 4 := by
  sorry

end Arxiv.«2612.15484»
