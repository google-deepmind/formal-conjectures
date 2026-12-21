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
import FormalConjectures.Wikipedia.Kakeya

/-! Transfer from centered segments, with dimension one handled separately. -/

namespace Centered084

open AffineMap MeasureTheory Kakeya

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Centered {n : ℕ} (S : Set (E n)) : Prop :=
  ∀ v : E n, ‖v‖ = 1 → ∃ x : E n,
    {y | ∃ t ∈ Set.Icc (-(1/2 : ℝ)) (1/2), y = x + t • v} ⊆ S

theorem center {n : ℕ} {S : Set (E n)} (hs : IsKakeya S) : Centered S := by
  intro v hv
  obtain ⟨a, ha⟩ := hs v hv
  refine ⟨a + (1/2 : ℝ) • v, ?_⟩
  rintro y ⟨t, ⟨ht, ht'⟩, rfl⟩
  apply ha
  refine ⟨1/2 + t, ⟨by linarith, by linarith⟩, ?_⟩
  simp only [lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, add_smul]
  abel

theorem transfer
    (ext : ∀ n : ℕ, 2 ≤ n → ∀ S : Set (E n), Centered S → dimH S = n)
    (n : ℕ) (hn : 0 < n) : KakeyaSetConjectureDim n := by
  by_cases h : n = 1
  · subst n
    exact kakeya_1d
  intro S hs
  exact ext n (by omega) S (center hs)

#print axioms center
#print axioms transfer

end Centered084
