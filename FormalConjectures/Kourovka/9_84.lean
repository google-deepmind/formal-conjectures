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
# Problem 9.84

by V. P. Shunkov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 9.84.
-/

@[expose] public section

namespace Kourovka.«9.84»

/-- A group is binary finite if every two of its elements generate a finite subgroup. -/
def IsBinaryFinite (G : Type*) [Group G] : Prop :=
  ∀ x y : G, Finite (Subgroup.closure ({x, y} : Set G))

/-- A group is locally finite if every finitely generated subgroup is finite. -/
def IsLocallyFiniteGroup (G : Type*) [Group G] : Prop :=
  ∀ S : Set G, S.Finite → Finite (Subgroup.closure S)

/-- a) Is every binary finite $2$-group of finite exponent locally finite? -/
@[category research open, question, AMS 20]
theorem kourovka_9_84 :
    ∀ (G : Type) (_ : Group G), IsPGroup 2 G → Monoid.ExponentExists G →
      IsBinaryFinite G → IsLocallyFiniteGroup G := by
  sorry

/-- b) For a prime $p > 2$, is every binary finite $p$-group of finite exponent locally finite? -/
@[category research open, question, AMS 20]
theorem kourovka_9_84.variants.b :
    ∀ p : ℕ, p.Prime → 2 < p →
      ∀ (G : Type) (_ : Group G), IsPGroup p G → Monoid.ExponentExists G →
        IsBinaryFinite G → IsLocallyFiniteGroup G := by
  sorry

/-- Every locally finite group is binary finite. -/
@[category test, AMS 20]
theorem isBinaryFinite_of_isLocallyFiniteGroup (G : Type*) [Group G]
    (h : IsLocallyFiniteGroup G) : IsBinaryFinite G := by
  intro x y
  exact h {x, y} (by simp)

end Kourovka.«9.84»
