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
# Kourovka Problem 18.88

by M. Sapir

Can a finitely generated infinite group of finite exponent be the quotient of a
residually finite group by a locally finite normal subgroup?

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 18.88.
-/

@[expose] public section

namespace Kourovka.«18.88»

/-- A group has finite exponent when some positive integer annihilates every element. -/
def HasFiniteExponent (G : Type*) [Group G] : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ g : G, g ^ n = 1

/-- A group is locally finite when every finite subset generates a finite subgroup. -/
def IsLocallyFiniteGroup (G : Type*) [Group G] : Prop :=
  ∀ S : Finset G, (Subgroup.closure (S : Set G) : Set G).Finite

/--
**Kourovka 18.88.**

Is there a finitely generated infinite group of finite exponent that is isomorphic to
the quotient of a residually finite group by a locally finite normal subgroup?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_88 :
    ∃ (G : Type) (_ : Group G),
      Group.FG G ∧ Infinite G ∧ HasFiniteExponent G ∧
        ∃ (Γ : Type) (_ : Group Γ), Group.ResiduallyFinite Γ ∧
          ∃ (N : Subgroup Γ) (_ : N.Normal),
            IsLocallyFiniteGroup N ∧ Nonempty (G ≃* Γ ⧸ N) := by
  sorry

/-- The trivial group has finite exponent. -/
@[category test, AMS 20]
theorem punit_finiteExponent : HasFiniteExponent PUnit :=
  ⟨1, by decide, fun g => by simp⟩

/-- The trivial group is locally finite. -/
@[category test, AMS 20]
theorem punit_locallyFinite : IsLocallyFiniteGroup PUnit := by
  intro S
  exact Set.toFinite _

/-- A finite group has finite exponent. -/
@[category test, AMS 20]
theorem finite_finiteExponent (G : Type*) [Group G] [Finite G] : HasFiniteExponent G := by
  refine ⟨Nat.card G, Nat.card_pos, ?_⟩
  intro g
  exact pow_card_eq_one'

end Kourovka.«18.88»
