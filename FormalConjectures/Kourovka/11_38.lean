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
# Problem 11.38

by S. V. Ivanov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.38.
-/

@[expose] public section

namespace Kourovka.«11.38»

/--
A group is *Noetherian* if it satisfies the maximal condition on subgroups, equivalently if
every subgroup is finitely generated.
-/
def IsNoetherianGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG

/--
A group is *polycyclic* if it has a subnormal series with cyclic factors. Equivalently, it is
soluble and Noetherian, which is the form used here.
-/
def IsPolycyclicGroup (G : Type*) [Group G] : Prop :=
  Group.IsSolvable G ∧ IsNoetherianGroup G

/-- A group is *almost polycyclic* (polycyclic-by-finite) if it has a polycyclic subgroup of
finite index. -/
def IsAlmostPolycyclic (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsPolycyclicGroup H

/--
Does there exist a finitely presented Noetherian group which is not almost polycyclic?

Here a Noetherian group is a group satisfying the maximal condition on subgroups.
-/
@[category research open, question, AMS 20]
theorem kourovka_11_38 :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ IsNoetherianGroup G ∧
      ¬ IsAlmostPolycyclic G := by
  sorry

/-- Every polycyclic group is almost polycyclic. -/
@[category test, AMS 20]
theorem isAlmostPolycyclic_of_isPolycyclicGroup (G : Type) [Group G]
    (h : IsPolycyclicGroup G) : IsAlmostPolycyclic G :=
  by
  refine ⟨⊤, inferInstance, ?_, top_fg⟩
  have : Group.IsSolvable G := h.1
  exact Group.isSolvable_of_isSolvable_injective (f := (⊤ : Subgroup G).subtype)
    (⊤ : Subgroup G).subtype_injective
where
  top_fg (K : Subgroup ↥(⊤ : Subgroup G)) : K.FG := by
    obtain ⟨S, hS, hfin⟩ := (Subgroup.fg_iff _).mp (h.2 (K.map (⊤ : Subgroup G).subtype))
    refine (Subgroup.fg_iff _).mpr ⟨Subgroup.topEquiv.symm '' S, ?_, hfin.image _⟩
    apply Subgroup.map_injective (⊤ : Subgroup G).subtype_injective
    rw [MonoidHom.map_closure, ← hS]
    congr 1
    ext x
    simp

end Kourovka.«11.38»
