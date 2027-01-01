/-
Copyright 2027 The Formal Conjectures Authors.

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
# Counting Shellings of Complete Bipartite Graphs and Trees

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Junyao Peng.
Origin: [MIT SPUR 2018](https://math.mit.edu/research/undergraduate/spur/past-projects.html).
Reference: J. Peng, *Counting shellings of complete bipartite graphs and trees*, MIT SPUR final
paper, August 1, 2018.
-/

@[expose] public section

namespace REUF2F.Peng2021Counting
/-- The number of edge orderings in which each edge after the first meets an earlier edge
(Definitions 1.2-1.3). -/
noncomputable def shellingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {s : Fin (Nat.card G.edgeSet) ≃ G.edgeSet //
    ∀ i, 0 < i.val → ∃ j, j < i ∧ ∃ v ∈ (s i).val, v ∈ (s j).val}

/-- The complete tree, in which the root has `k` children and other nonleaves have `k - 1`
children (Conjecture 4.1, Figure 7). Vertices carry breadth-first labels. -/
def completeTree (k m : ℕ) :
    SimpleGraph (Fin ((k * (k - 1) ^ m - 2) / (k - 2))) :=
  SimpleGraph.fromRel fun a b ↦ b.val ≠ 0 ∧ a.val = (b.val - 2) / (k - 1)

/-- **Conjecture 4.1** (pp. 20-21). The complete depth-`m` tree maximizes the shelling number
among trees of the specified order and maximum degree at most `k`. -/
@[category research open, AMS 5]
theorem conjecture_4_1 (k m : ℕ) (hk : 3 ≤ k) (hm : 0 < m)
    (T : SimpleGraph (Fin ((k * (k - 1) ^ m - 2) / (k - 2))))
    (hT : T.IsTree) (hdegree : ∀ v, (T.neighborSet v).ncard ≤ k) :
    shellingNumber T ≤ shellingNumber (completeTree k m) := by
  sorry

end REUF2F.Peng2021Counting
