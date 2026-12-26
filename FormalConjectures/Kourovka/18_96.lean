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
# Problem 18.96

by N. M. Suchkov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.96.
-/


@[expose] public section

namespace Kourovka.«18.96»

/-- A group is locally finite if every finitely generated subgroup is finite. -/
def IsLocallyFiniteGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Finite H

/--
Suppose that a periodic group $G$ contains involutions and the centralizer of each involution is
locally finite. Is it true that $G$ has a nontrivial locally finite normal subgroup?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_96 :
    ∀ (G : Type) (_ : Group G), IsMulTorsion G → (∃ t : G, orderOf t = 2) →
      (∀ t : G, orderOf t = 2 → IsLocallyFiniteGroup (Subgroup.centralizer ({t} : Set G))) →
      ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ IsLocallyFiniteGroup N := by
  sorry

end Kourovka.«18.96»
