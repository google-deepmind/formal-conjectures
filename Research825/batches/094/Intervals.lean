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
import FormalConjectures.Wikipedia.MontgomeryPairCorrelationConjecture

/-! Specializations of the interval prediction, treating zero separately. -/

namespace Batch094

open MontgomeryPairCorrelationConjecture Filter
open scoped Classical

noncomputable def normalized (a b T : ℝ) : ℝ :=
  (zetaPairCorrelationCount T a b : ℝ) / ((T / (2 * Real.pi)) * Real.log T)

def Prediction : Prop :=
  ∀ a b : ℝ, a ≤ b →
    Tendsto (normalized a b) atTop
      (nhds ((∫ u in a..b, guePairKernel u) + if (0 : ℝ) ∈ Set.Icc a b then 1 else 0))

theorem positive (h : Prediction) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Tendsto (normalized a b) atTop (nhds (∫ u in a..b, guePairKernel u)) := by
  have hn : (0 : ℝ) ∉ Set.Icc a b := fun hc => (not_le_of_gt ha) hc.1
  simpa only [ite_eq_right hn, add_zero] using h a b hab.le

theorem diagonal (h : Prediction) :
    Tendsto (normalized 0 0) atTop (nhds 1) := by
  simpa using h 0 0 le_rfl

theorem singleton (h : Prediction) (a : ℝ) (ha : a ≠ 0) :
    Tendsto (normalized a a) atTop (nhds 0) := by
  have hn : (0 : ℝ) ∉ Set.Icc a a := fun hc => ha (le_antisymm hc.1 hc.2)
  have ht := h a a le_rfl
  rw [ite_eq_right hn] at ht
  simpa using ht

#print axioms positive
#print axioms diagonal
#print axioms singleton

end Batch094
