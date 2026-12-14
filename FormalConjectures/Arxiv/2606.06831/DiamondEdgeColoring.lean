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
# Proper edge colorings with rainbow diamonds

A *diamond* is the graph $K_4$ minus an edge. A *D-coloring* of a graph `G` is a proper edge
coloring such that every diamond subgraph of `G` is rainbow, meaning that its five edges get
distinct colors. The *D-chromatic index* $\chi'_D(G)$ is the least number of colors in a D-coloring
of `G`. This is a weakening of the B-coloring of Gyárfás and Sárközy.

In analogy with the Erdős–Nešetřil conjecture on the strong chromatic index, the paper conjectures
that $\chi'_D(G) \le \Delta^2 / 2 + \Delta / 2$ for every graph of maximum degree $\Delta$. The
bound would be sharp, since $K_{\Delta+1}$ needs $\binom{\Delta + 1}{2}$ colors. The paper verifies
the conjecture for $\Delta \le 5$ and proves the general upper bound $9 \Delta^2 / 16 + \Delta / 2$.

*Reference:* [arxiv/2606.06831](https://arxiv.org/abs/2606.06831)
**Proper edge coloring with rainbow diamonds**
-/

@[expose] public section

namespace Arxiv.«2606.06831»

open SimpleGraph

variable {V : Type*}

/-- An edge coloring `c` of `G` is a D-coloring if it is proper and every diamond subgraph is
rainbow. The coloring is a function on the edges of `G`, that is on the subtype `G.edgeSet`, so
that a graph with no edges has the empty coloring and uses no colors.

A diamond has a vertex pair $a, b$ joined to two vertices $x, y$, with $a \sim b$, and `x`, `y` both
adjacent to `a` and `b`. Its only pairs of disjoint edges are $ax, by$ and $ay, bx$; all other pairs
of edges meet and are separated by properness. -/
def IsDColoring (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) : Prop :=
  (∀ u v w (huv : G.Adj u v) (huw : G.Adj u w), v ≠ w →
    c ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ≠ c ⟨s(u, w), G.mem_edgeSet.mpr huw⟩) ∧
  ∀ a b x y (hax : G.Adj a x) (hay : G.Adj a y) (hbx : G.Adj b x) (hby : G.Adj b y),
    G.Adj a b → x ≠ y →
    c ⟨s(a, x), G.mem_edgeSet.mpr hax⟩ ≠ c ⟨s(b, y), G.mem_edgeSet.mpr hby⟩ ∧
    c ⟨s(a, y), G.mem_edgeSet.mpr hay⟩ ≠ c ⟨s(b, x), G.mem_edgeSet.mpr hbx⟩

/-- The D-chromatic index of `G`: the least number of colors in a D-coloring. -/
noncomputable def dChromaticIndex (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ c : G.edgeSet → Fin k, IsDColoring G c}

/--
**Conjecture 1.4** of the paper: every finite graph of maximum degree $\Delta$ has D-chromatic index
at most $\Delta^2 / 2 + \Delta / 2 = \binom{\Delta + 1}{2}$.
-/
@[category research open, AMS 5]
theorem d_chromatic_index_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    dChromaticIndex G ≤ (G.maxDegree + 1).choose 2 := by
  sorry

end Arxiv.«2606.06831»
