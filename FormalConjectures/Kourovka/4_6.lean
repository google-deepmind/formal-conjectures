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
# Problem 4.6

by V. A. Artamonov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 4.6.
-/

@[expose] public section

namespace Kourovka.«4.6»

/-- A group is metabelian if its second derived subgroup is trivial. -/
def IsMetabelian (G : Type*) [Group G] : Prop :=
  Subgroup.derivedSeries G 2 = ⊥

/-- $P$ is projective in the variety of metabelian groups: it is metabelian, and every
homomorphism from $P$ to a metabelian group $B$ lifts along every surjective homomorphism
$A \to B$ from a metabelian group $A$. -/
def IsProjectiveMetabelian (P : Type) [Group P] : Prop :=
  IsMetabelian P ∧
    ∀ (A B : Type) [Group A] [Group B], IsMetabelian A → IsMetabelian B →
      ∀ π : A →* B, Function.Surjective π →
        ∀ f : P →* B, ∃ g : P →* A, π.comp g = f

/-- $F$ is a free group in the variety of metabelian groups: it is metabelian and has a set of
generators such that every map from these generators to a metabelian group extends uniquely to a
homomorphism. -/
def IsFreeMetabelian (F : Type) [Group F] : Prop :=
  IsMetabelian F ∧ ∃ (X : Type) (ι : X → F),
    ∀ (K : Type) [Group K], IsMetabelian K → ∀ f : X → K,
      ∃! φ : F →* K, ∀ x : X, φ (ι x) = f x

/--
(P. Hall). Are the projective groups in the variety of metabelian groups free?
-/
@[category research open, question, AMS 20]
theorem kourovka_4_6 :
    ∀ (P : Type) [Group P], IsProjectiveMetabelian P → IsFreeMetabelian P := by
  sorry

/-- Every abelian group is metabelian. -/
@[category test, AMS 20]
theorem isMetabelian_of_commGroup (G : Type*) [CommGroup G] : IsMetabelian G := by
  have h : Subgroup.derivedSeries G 1 = ⊥ := by
    rw [Subgroup.derivedSeries_one, commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    intro y _
    exact mul_comm y x
  unfold IsMetabelian
  rw [Subgroup.derivedSeries_succ, h]
  simp

/-- Every free metabelian group is projective in the variety of metabelian groups. -/
@[category test, AMS 20]
theorem isProjectiveMetabelian_of_isFreeMetabelian (F : Type) [Group F]
    (hF : IsFreeMetabelian F) : IsProjectiveMetabelian F := by
  classical
  obtain ⟨hm, X, ι, hι⟩ := hF
  refine ⟨hm, ?_⟩
  intro A B _ _ hA hB π hπ f
  choose a ha using fun x : X => hπ (f (ι x))
  obtain ⟨g, hg, -⟩ := hι A hA a
  obtain ⟨u, -, hu⟩ := hι B hB (fun x => f (ι x))
  refine ⟨g, ?_⟩
  have h1 : π.comp g = u := hu _ (fun x => by simp [hg x, ha x])
  have h2 : f = u := hu _ (fun _ => rfl)
  exact h1.trans h2.symm

end Kourovka.«4.6»
