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
# Variations of Helly's theorem for convex splinters

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Pablo Soberon and Iris Ye.
Origin: [NYC Discrete Math REU 2024](https://geometrynyc.wixsite.com/home/previous-years).
Reference: P. Soberon and I. Ye, *Variations of Helly's theorem for convex splinters*,
arXiv:2606.23437v1 (2026), 12 pp.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Soberon2026Variations
/-- A linear partition: a finite union of affine spaces for which every choice of affinely
independent subsets has affinely independent union (Definition 4.1). -/
def IsLinearPartition {d : ℕ} (C : Set (Fin d → ℝ)) : Prop :=
  ∃ (s : ℕ) (A : Fin s → AffineSubspace ℝ (Fin d → ℝ)),
    C = ⋃ i, (A i : Set (Fin d → ℝ)) ∧
    ∀ U : Fin s → Set (Fin d → ℝ),
      (∀ i, U i ⊆ (A i : Set (Fin d → ℝ))) →
      (∀ i, AffineIndependent ℝ (fun x : U i ↦ (x : Fin d → ℝ))) →
      AffineIndependent ℝ (fun x : (⋃ i, U i) ↦ (x : Fin d → ℝ))

/-- **Unnumbered conjecture** (after Theorem 4.4, p. 8). The dual VC dimension of linear
partitions in positive-dimensional real affine space is `d + 1`.

The dual VC dimension is expressed as an attained maximum of the sizes of fully realized
membership patterns. -/
@[category research open, AMS 52]
theorem dual_vc_dimension_linear_partitions (d : ℕ) (hd : 0 < d) :
    IsGreatest {m : ℕ | ∃ C : Fin m → Set (Fin d → ℝ),
      (∀ i, IsLinearPartition (C i)) ∧
      let traces : Set (Finset (Fin m)) :=
        {t | ∃ x : Fin d → ℝ, ∀ i, x ∈ C i ↔ i ∈ t}
      (Set.toFinite traces).toFinset.Shatters Finset.univ} (d + 1) := by
  sorry

end REUF2F.Soberon2026Variations
