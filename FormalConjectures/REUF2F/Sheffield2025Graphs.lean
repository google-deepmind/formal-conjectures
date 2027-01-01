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
# Graphs With the Same Edge Count in Each Neighborhood

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Nathan S. Sheffield and Zoe Xi.
Origin: [University of Minnesota Duluth REU 2024](https://www.d.umn.edu/~jgallian/progbib.html).
Reference: N. S. Sheffield and Z. Xi, *Graphs With the Same Edge Count in Each Neighborhood*,
arXiv:2507.14473.
-/

@[expose] public section

namespace REUF2F.Sheffield2025Graphs
open scoped Classical in
/-- Every vertex has degree `r` and its open neighborhood induces `c` edges (Section 1). -/
def IsTriangleRegular {V : Type*} [Fintype V] (G : SimpleGraph V) (r c : ℕ) : Prop :=
  G.IsRegularOfDegree r ∧ ∀ v, (G.induce (G.neighborSet v)).edgeSet.ncard = c

/-- **Conjecture 1**. Every pair realized by a finite nonempty triangle-regular graph is
realized by a finite abelian Cayley graph. -/
@[category research open, AMS 5]
theorem conjecture_1 {V : Type*} [Fintype V] [Nonempty V]
    (r c : ℕ) (G : SimpleGraph V) (hG : IsTriangleRegular G r c) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (S : Set A),
      0 ∉ S ∧ (∀ a, a ∈ S ↔ -a ∈ S) ∧
        IsTriangleRegular (SimpleGraph.addCayley S) r c := by
  sorry

end REUF2F.Sheffield2025Graphs
