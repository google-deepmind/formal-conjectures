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
# Problem 20.94

by A. I. Sozutov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.94
(with definitions from Problems 6.53 and 14.101).
-/

@[expose] public section

namespace Kourovka.«20.94»

/--
Does there exist an infinite periodic simple group saturated with finite Frobenius groups?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_94 :
    ∃ (G : Type) (_ : Group G),
      Infinite G ∧ IsPeriodic G ∧ IsSimpleGroup G ∧ IsSaturatedWithFiniteFrobenius G := by
  sorry

/-- No abelian group is a Frobenius group. -/
@[category test, AMS 20]
theorem not_isFrobeniusGroup_of_comm (G : Type*) [CommGroup G] : ¬ IsFrobeniusGroup G := by
  rintro ⟨F, H, _, hF, hH, _, hFH, hconj, _⟩
  have ⟨f, hf, hf1⟩ : ∃ f ∈ F, f ≠ 1 := by
    by_contra h
    push Not at h
    exact hF (Subgroup.eq_bot_iff_forall F |>.mpr h)
  have ⟨x, hx, hx1⟩ : ∃ x ∈ H, x ≠ 1 := by
    by_contra h
    push Not at h
    exact hH (Subgroup.eq_bot_iff_forall H |>.mpr h)
  have hfH : f ∉ H := fun hfH => hf1 (by
    have : f ∈ F ⊓ H := ⟨hf, hfH⟩
    rwa [hFH, Subgroup.mem_bot] at this)
  exact hx1 (hconj f hfH x hx (by simpa [mul_comm] using hx))

/-- Every finite group is periodic. -/
@[category test, AMS 20]
theorem isPeriodic_of_finite (G : Type*) [Group G] [Finite G] : IsPeriodic G :=
  fun g => isOfFinOrder_of_finite g

end Kourovka.«20.94»
