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
# Problem 4.11

by G. Baumslag

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 4.11.
-/

@[expose] public section

namespace Kourovka.«4.11»

/-- A class of groups, represented by a predicate on groups. -/
abbrev GroupClass := ∀ (G : Type) [Group G], Prop

/-- A class of groups is a *variety* if it consists of all groups satisfying some fixed set of
identities, written as words in countably many variables. -/
def IsVariety (V : GroupClass) : Prop :=
  ∃ W : Set (FreeGroup ℕ), ∀ (G : Type) [Group G],
    V G ↔ ∀ w ∈ W, ∀ f : FreeGroup ℕ →* G, f w = 1

/-- $F$ is the free group of rank $2$ in the variety $V$. -/
def IsFreeRankTwo (V : GroupClass) (F : Type) [Group F] : Prop :=
  V F ∧ ∃ ι : Fin 2 → F,
    ∀ (K : Type) [Group K], V K → ∀ f : Fin 2 → K,
      ∃! φ : F →* K, ∀ x : Fin 2, φ (ι x) = f x

/-- The multiplicator (Schur multiplier) $M(G) = H_2(G, \mathbb{Z})$ of a group $G$. -/
noncomputable abbrev multiplicator (G : Type) [Group G] : Type :=
  groupHomology (Rep.trivial ℤ G ℤ) 2

/--
Let $F$ be the free group of rank $2$ in some variety of groups. If $F$ is not finitely presented,
is the multiplicator of $F$ necessarily infinitely generated?

Finite presentability is understood in the category of all groups.
-/
@[category research open, question, AMS 20]
theorem kourovka_4_11 :
    ∀ V : GroupClass, IsVariety V →
      ∀ (F : Type) [Group F], IsFreeRankTwo V F →
        ¬ Group.IsFinitelyPresented F → ¬ AddGroup.FG (multiplicator F) := by
  sorry

/-- The absolutely free group of rank $2$ is the free group of rank $2$ in the variety of all
groups. -/
@[category test, AMS 20]
theorem isFreeRankTwo_freeGroup :
    IsFreeRankTwo (fun _ _ => True) (FreeGroup (Fin 2)) := by
  refine ⟨trivial, FreeGroup.of, ?_⟩
  intro K _ _ f
  refine ⟨FreeGroup.lift f, fun x => FreeGroup.lift_apply_of, ?_⟩
  intro φ hφ
  apply FreeGroup.ext_hom
  intro x
  simp [hφ x]

end Kourovka.«4.11»
