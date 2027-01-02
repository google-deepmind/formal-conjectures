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
# Problem 16.64

by O. Macedońska

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.64.
-/

@[expose] public section

namespace Kourovka.«16.64»

/-- A class of groups, represented by a predicate on groups. -/
abbrev GroupClass := ∀ (G : Type) [Group G], Prop

/-- A class of groups is a *variety* if it consists of all groups satisfying some fixed set of
identities, written as words in countably many variables. -/
def IsVariety (V : GroupClass) : Prop :=
  ∃ W : Set (FreeGroup ℕ), ∀ (G : Type) [Group G],
    V G ↔ ∀ w ∈ W, ∀ f : FreeGroup ℕ →* G, f w = 1

/-- A variety is *pseudo-abelian* if it is non-abelian but every finite group in it is abelian. -/
def IsPseudoAbelian (V : GroupClass) : Prop :=
  IsVariety V ∧
    (∃ (G : Type) (_ : Group G), V G ∧ ∃ x y : G, x * y ≠ y * x) ∧
    ∀ (G : Type) (_ : Group G), V G → Finite G → ∀ x y : G, x * y = y * x

/-- A variety is a *t-variety* if normality of subgroups is transitive in every group of the
variety. -/
def IsTVariety (V : GroupClass) : Prop :=
  IsVariety V ∧
    ∀ (G : Type) (_ : Group G), V G →
      ∀ H K L : Subgroup G, H ≤ K → K ≤ L →
        (H.subgroupOf K).Normal → (K.subgroupOf L).Normal → (H.subgroupOf L).Normal

/--
Is every pseudo-abelian variety of groups a t-variety?

Every non-abelian t-variety is pseudo-abelian, and the pseudo-abelian varieties constructed by
Olshanskii are t-varieties.
-/
@[category research open, question, AMS 20]
theorem kourovka_16_64 :
    ∀ V : GroupClass, IsPseudoAbelian V → IsTVariety V := by
  sorry

/-- The class of all groups is not pseudo-abelian. -/
@[category test, AMS 20]
theorem not_isPseudoAbelian_all : ¬ IsPseudoAbelian (fun _ _ => True) := by
  rintro ⟨-, -, h⟩
  have hc := h (Equiv.Perm (Fin 3)) inferInstance trivial inferInstance
    (Equiv.swap 0 1) (Equiv.swap 1 2)
  exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
    Equiv.swap 1 2 * Equiv.swap 0 1) hc

end Kourovka.«16.64»
