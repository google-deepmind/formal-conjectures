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
# Problem 20.95

by A. I. Sozutov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.95
(with definitions from Problems 6.53 and 14.101).
-/

@[expose] public section

namespace Kourovka.«20.95»

/--
Is a periodic group a Frobenius group if it is saturated with finite Frobenius groups, contains an
involution, and does not contain non-cyclic subgroups of order $4$?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_95 :
    ∀ (G : Type) (_ : Group G),
      IsPeriodic G →
      IsSaturatedWithFiniteFrobenius G →
      (∃ x : G, orderOf x = 2) →
      (∀ H : Subgroup G, Nat.card H = 4 → IsCyclic H) →
      IsFrobeniusGroup G := by
  sorry

/-- A trivial group is not a Frobenius group. -/
@[category test, AMS 20]
theorem not_isFrobeniusGroup_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    ¬ IsFrobeniusGroup G := by
  rintro ⟨F, _, _, hF, _⟩
  exact hF (Subsingleton.elim F ⊥)

/-- Every finite group is periodic. -/
@[category test, AMS 20]
theorem isPeriodic_of_finite (G : Type*) [Group G] [Finite G] : IsPeriodic G :=
  fun g => isOfFinOrder_of_finite g

end Kourovka.«20.95»
