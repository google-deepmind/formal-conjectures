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
# On structural decompositions of finite frames

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Alice Z.-Y. Chan, Martin S. Copenhaver, Sivaram K. Narayan, Logan Stokols,
and Allison Theobold.
Origin: [Central Michigan University REU 2013](https://arxiv.org/abs/1411.6138).
Reference: A. Z.-Y. Chan, M. S. Copenhaver, S. K. Narayan, L. Stokols, and A. Theobold, *On
structural decompositions of finite frames*, Adv. Comput. Math. **42** (2016), 721-756;
doi:10.1007/s10444-015-9440-1.
-/

@[expose] public section

namespace REUF2F.Chan2016Structural
open scoped RealInnerProductSpace

open scoped Classical in
/-- The factor poset: the indexed tight subframes, together with the empty set (Definition 7). -/
noncomputable def factorPoset {n k : ℕ} (F : Fin k → EuclideanSpace ℝ (Fin n)) :
    Finset (Finset (Fin k)) :=
  {s | s = ∅ ∨
    ∃ A > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
      ∑ i ∈ s, ⟪x, F i⟫ ^ 2 = A * ‖x‖ ^ 2}

open scoped Classical in
/-- The scalability poset: the subframes admitting a nonnegative Parseval scaling, with the empty
set included by convention (Definitions 13 and 16). -/
noncomputable def scalabilityPoset {n k : ℕ} (F : Fin k → EuclideanSpace ℝ (Fin n)) :
    Finset (Finset (Fin k)) :=
  {s | s = ∅ ∨
    ∃ w : Fin k → ℝ, (∀ i ∈ s, 0 ≤ w i) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ∑ i ∈ s, w i * ⟪x, F i⟫ ^ 2 = ‖x‖ ^ 2}

/-- **Conjecture 3**. Unit-norm frames with the same scalability poset admit a
strict scaling reproducing the factor poset of either frame that is tight. -/
@[category research open, AMS 15 42]
theorem conjecture_3 {n k : ℕ} (F G : Fin k → EuclideanSpace ℝ (Fin n))
    (hF : Submodule.span ℝ (Set.range F) = ⊤)
    (hFunit : ∀ i, ‖F i‖ = 1) (hGunit : ∀ i, ‖G i‖ = 1)
    (hG : ∃ A > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
      ∑ i, ⟪x, G i⟫ ^ 2 = A * ‖x‖ ^ 2)
    (hsame : scalabilityPoset F = scalabilityPoset G) :
    ∃ w : Fin k → ℝ, (∀ i, 0 < w i) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ∑ i, w i * ⟪x, F i⟫ ^ 2 = ‖x‖ ^ 2) ∧
      factorPoset (fun i ↦ √(w i) • F i) = factorPoset G := by
  sorry

end REUF2F.Chan2016Structural
