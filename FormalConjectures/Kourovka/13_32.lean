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
# Problem 13.32

by V. M. Kopytov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.32.
-/

@[expose] public section

namespace Kourovka.«13.32»

/-- A relation on a group is a *semilinear order* if it is a partial order, directed upwards,
whose cone of positive elements $\{x \mid 1 \le x\}$ is linearly ordered, and which is invariant
under right multiplication. -/
def IsSemilinearOrder {G : Type*} [Group G] (r : G → G → Prop) : Prop :=
  IsPartialOrder G r ∧
    Directed r (id : G → G) ∧
    (∀ x y : G, r 1 x → r 1 y → r x y ∨ r y x) ∧
    ∀ x y z : G, r x y → r (x * z) (y * z)

/-- A relation on a group is a *right order* if it is a linear order invariant under right
multiplication. -/
def IsRightOrder {G : Type*} [Group G] (r : G → G → Prop) : Prop :=
  IsLinearOrder G r ∧ ∀ x y z : G, r x y → r (x * z) (y * z)

/--
(Well-known problem). Can every semilinear order of a group be extended to a right order of the
group?
-/
@[category research open, question, AMS 6 20]
theorem kourovka_13_32 :
    ∀ (G : Type) [Group G] (r : G → G → Prop), IsSemilinearOrder r →
      ∃ s : G → G → Prop, IsRightOrder s ∧ ∀ x y : G, r x y → s x y := by
  sorry

/-- Every right order is a semilinear order. -/
@[category test, AMS 6 20]
theorem IsRightOrder.isSemilinearOrder {G : Type*} [Group G] {r : G → G → Prop}
    (h : IsRightOrder r) : IsSemilinearOrder r := by
  obtain ⟨hl, hr⟩ := h
  have := hl
  refine ⟨inferInstance, ?_, ?_, hr⟩
  · intro x y
    rcases Std.Total.total (r := r) x y with hxy | hyx
    · exact ⟨y, hxy, Std.Refl.refl y⟩
    · exact ⟨x, Std.Refl.refl x, hyx⟩
  · intro x y _ _
    exact Std.Total.total (r := r) x y

end Kourovka.«13.32»
