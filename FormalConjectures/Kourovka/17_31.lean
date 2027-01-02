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
# Problem 17.31

by V. V. Bludov and A. H. Rhemtulla

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.31.
-/

@[expose] public section

namespace Kourovka.«17.31»

/-- A group is right-orderable if it has a strict total order invariant under right
multiplication. -/
def IsRightOrderable (G : Type*) [Group G] : Prop :=
  ∃ r : G → G → Prop, IsStrictTotalOrder G r ∧ ∀ a b c : G, r a b → r (a * c) (b * c)

@[category test, AMS 20]
theorem isRightOrderable_int : IsRightOrderable (Multiplicative ℤ) :=
  ⟨(· < ·), inferInstance, fun _ _ c h ↦ mul_lt_mul_left h c⟩

/--
Can a soluble right-orderable group have finite quotient by the derived subgroup?

The trivial group has this property, so the group is required to be nontrivial. The quotient
by the derived subgroup is `Group.Abelianization G`.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_31 :
    ∃ (G : Type) (_ : Group G), Nontrivial G ∧ Group.IsSolvable G ∧ IsRightOrderable G ∧
      Finite (Group.Abelianization G) := by
  sorry

end Kourovka.«17.31»
