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

A *diamond* is the graph `K₄` minus an edge. A *D-coloring* of a graph `G` is a proper edge coloring
such that every diamond subgraph of `G` is rainbow, meaning that its five edges get distinct colors.
The *D-chromatic index* `χ'_D(G)` is the least number of colors in a D-coloring of `G`. This is a
weakening of the B-coloring of Gyárfás and Sárközy.

In analogy with the Erdős–Nešetřil conjecture on the strong chromatic index, the paper conjectures
that `χ'_D(G) ≤ Δ² / 2 + Δ / 2` for every graph of maximum degree `Δ`. The bound would be sharp,
since `K_{Δ+1}` needs `(Δ + 1).choose 2` colors. The paper verifies the conjecture for `Δ ≤ 5` and
proves the general upper bound `9 Δ² / 16 + Δ / 2`.

*Reference:* [arxiv/2606.06831](https://arxiv.org/abs/2606.06831)
**Proper edge coloring with rainbow diamonds**
-/

@[expose] public section

namespace Arxiv.«2606.06831»

open SimpleGraph

variable {V : Type*}

/-- An edge coloring `c` of `G` is a D-coloring if it is proper and every diamond subgraph is
rainbow. The colors are values of `c` on the edges of `G`, written as unordered pairs.

A diamond has a vertex pair `a, b` joined to two vertices `x, y`, with `a ~ b`, and `x`, `y` both
adjacent to `a` and `b`. Its only pairs of disjoint edges are `ax, by` and `ay, bx`; all other pairs
of edges meet and are separated by properness. -/
def IsDColoring (G : SimpleGraph V) {k : ℕ} (c : Sym2 V → Fin k) : Prop :=
  (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
  ∀ a b x y, G.Adj a b → G.Adj a x → G.Adj a y → G.Adj b x → G.Adj b y → x ≠ y →
    c s(a, x) ≠ c s(b, y) ∧ c s(a, y) ≠ c s(b, x)

/-- The D-chromatic index of `G`: the least number of colors in a D-coloring. -/
noncomputable def dChromaticIndex (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ c : Sym2 V → Fin k, IsDColoring G c}

/--
**Conjecture 1.4** of the paper: every finite graph of maximum degree `Δ` has D-chromatic index at
most `Δ² / 2 + Δ / 2 = (Δ + 1).choose 2`.
-/
@[category research open, AMS 5]
theorem d_chromatic_index_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    dChromaticIndex G ≤ (G.maxDegree + 1).choose 2 := by
  sorry

end Arxiv.«2606.06831»
