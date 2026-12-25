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
# Infinite-index free subgroups of finitely presented groups

Kourovka Notebook Problem 21.138 asks whether an infinite finitely presented group in which
every subgroup of infinite index is free must be a free group or a surface group.

A surface group is the fundamental group of a closed aspherical surface. This includes the
orientable surface groups of genus at least $1$ and the non-orientable surface groups of genus
at least $2$, so the torus group and the Klein bottle group are included. Mathlib records an
infinite index by `Subgroup.index = 0`. Wilton proved the corresponding statements for
one-relator groups and for residually finite groups satisfying extra hypotheses. The December
2026 Kourovka Notebook lists Problem 21.138 with no solution comment.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 21.138.
- H. Wilton, *Surface groups among cubulated hyperbolic and one-relator groups*,
  arXiv:2406.02121, 2024.
-/

@[expose] public section

namespace InfiniteIndexFreeSubgroups

/-- The standard relator of the orientable surface group of genus `g`. -/
def orientableSurfaceRelator (g : ℕ) : FreeGroup (Fin (2 * g)) :=
  ((List.finRange g).map fun i =>
    let a := FreeGroup.of ⟨2 * i.1, by omega⟩
    let b := FreeGroup.of ⟨2 * i.1 + 1, by omega⟩
    a * b * a⁻¹ * b⁻¹).prod

/-- The orientable surface group of genus `g`. -/
abbrev OrientableSurfaceGroup (g : ℕ) :=
  PresentedGroup ({orientableSurfaceRelator g} : Set (FreeGroup (Fin (2 * g))))

/-- The standard relator of the non-orientable surface group of genus `g`. -/
def nonorientableSurfaceRelator (g : ℕ) : FreeGroup (Fin g) :=
  ((List.finRange g).map fun i => FreeGroup.of i ^ 2).prod

/-- The non-orientable surface group of genus `g`. -/
abbrev NonorientableSurfaceGroup (g : ℕ) :=
  PresentedGroup ({nonorientableSurfaceRelator g} : Set (FreeGroup (Fin g)))

/-- A surface group is the fundamental group of a closed aspherical surface, orientable or
non-orientable. -/
def IsSurfaceGroup (G : Type*) [Group G] : Prop :=
  (∃ g : ℕ, 1 ≤ g ∧ Nonempty (G ≃* OrientableSurfaceGroup g)) ∨
    ∃ g : ℕ, 2 ≤ g ∧ Nonempty (G ≃* NonorientableSurfaceGroup g)

/-- The whole group has index $1$, so its index is not the Mathlib code $0$ for infinite index. -/
@[category test, AMS 20]
theorem index_top_ne_zero (G : Type*) [Group G] : (⊤ : Subgroup G).index ≠ 0 := by
  simp [Subgroup.index_top]

/-- The trivial subgroup of an infinite group has infinite index, recorded as index $0$. -/
@[category test, AMS 20]
theorem index_bot_eq_zero_of_infinite (G : Type*) [Group G] [Infinite G] :
    (⊥ : Subgroup G).index = 0 := by
  simp [Subgroup.index_bot, Nat.card_eq_zero_of_infinite]

/-- A free group of finite rank is finitely presented. -/
@[category test, AMS 20]
theorem isFinitelyPresented_freeGroup (n : ℕ) :
    Group.IsFinitelyPresented (FreeGroup (Fin n)) :=
  inferInstance

/-- A free group is a free group in the sense of `IsFreeGroup`. -/
@[category test, AMS 20]
theorem isFreeGroup_freeGroup (n : ℕ) : IsFreeGroup (FreeGroup (Fin n)) :=
  inferInstance

/-- Every closed surface group in the range above is finitely presented. -/
@[category test, AMS 20]
theorem isFinitelyPresented_surfaceGroup (g : ℕ) :
    Group.IsFinitelyPresented (OrientableSurfaceGroup g) ∧
      Group.IsFinitelyPresented (NonorientableSurfaceGroup g) :=
  ⟨inferInstance, inferInstance⟩

/-- **Kourovka Notebook Problem 21.138.** Must an infinite finitely presented group in which
every subgroup of infinite index is free be a free group or a surface group? -/
@[category research open, question, AMS 20]
theorem kourovka_21_138 :
    ∀ (G : Type) [Group G] [Infinite G] [Group.IsFinitelyPresented G],
      (∀ H : Subgroup G, H.index = 0 → IsFreeGroup H) →
        IsFreeGroup G ∨ IsSurfaceGroup G := by
  sorry

end InfiniteIndexFreeSubgroups
