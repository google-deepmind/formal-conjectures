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
# Noncrossing Monochromatic Subtrees and Staircases in 0-1 Matrices

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Siyuan Cai, Gillian Grindstaff, Andras Gyarfas, and Warren Shull.
Origin: [Budapest Semesters in Mathematics 2012](https://www.bsmath.hu/staircasefinal.pdf).
Reference: S. Cai, G. Grindstaff, A. Gyarfas, and W. Shull, *Noncrossing monochromatic subtrees
and staircases in 0-1 matrices*, J. Discrete Math. (2014), Article 731519, 5 pp.;
doi:10.1155/2014/731519.
-/

@[expose] public section

namespace REUF2F.Cai2014Noncrossing
/-- A homogeneous staircase: it moves strictly right within a row or strictly down within a
column, and all its entries have one common value (Section 1). -/
def IsHomogeneousStaircase {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (s : List (Fin n × Fin n)) : Prop :=
  (∃ b : Bool, ∀ p ∈ s, A p.1 p.2 = b) ∧
    s.IsChain (fun p q ↦
      (p.1 = q.1 ∧ p.2 < q.2) ∨ (p.2 = q.2 ∧ p.1 < q.1))

/-- **Conjecture 8** (manuscript Conjecture 2). Every `n × n` binary matrix contains a homogeneous
staircase with at least `n - 1` entries.

The stronger two-color sum conjecture, withdrawn in the published article, is not asserted. -/
@[category research open, AMS 5]
theorem conjecture_8 {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    ∃ s : List (Fin n × Fin n), IsHomogeneousStaircase A s ∧ n - 1 ≤ s.length := by
  sorry

end REUF2F.Cai2014Noncrossing
