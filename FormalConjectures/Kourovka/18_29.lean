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
# Problem 18.29

by A. F. Vasil'ev

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.29.
-/

@[expose] public section

namespace Kourovka.«18.29»

open scoped Pointwise

/-- A class of groups, represented by a predicate on groups. -/
abbrev GroupClass := ∀ (G : Type) [Group G], Prop

/--
A *formation* of finite groups: a nonempty class of finite groups, closed under isomorphisms and
homomorphic images, such that if $G/N$ and $G/M$ belong to the class for normal subgroups $N$ and
$M$, then so does $G/(N \cap M)$.
-/
def IsFormation (F : GroupClass) : Prop :=
  (∃ (G : Type) (_ : Group G), F G) ∧
  (∀ (G : Type) [Group G], F G → Finite G) ∧
  (∀ (G H : Type) [Group G] [Group H], Nonempty (G ≃* H) → F G → F H) ∧
  (∀ (G : Type) [Group G], F G → ∀ (N : Subgroup G) [N.Normal], F (G ⧸ N)) ∧
  (∀ (G : Type) [Group G], Finite G →
    ∀ (N M : Subgroup G) [N.Normal] [M.Normal],
      F (G ⧸ N) → F (G ⧸ M) → F (G ⧸ (N ⊓ M)))

/--
A *Fitting class* of finite groups: a nonempty class of finite groups, closed under isomorphisms
and normal subgroups, and containing every finite group that is the product of two of its normal
subgroups belonging to the class.
-/
def IsFittingClass (F : GroupClass) : Prop :=
  (∃ (G : Type) (_ : Group G), F G) ∧
  (∀ (G : Type) [Group G], F G → Finite G) ∧
  (∀ (G H : Type) [Group G] [Group H], Nonempty (G ≃* H) → F G → F H) ∧
  (∀ (G : Type) [Group G], F G → ∀ N : Subgroup G, N.Normal → F N) ∧
  (∀ (G : Type) [Group G], Finite G →
    ∀ N M : Subgroup G, N.Normal → M.Normal → N ⊔ M = ⊤ → F N → F M → F G)

/--
A subgroup $H$ of $G$ is *abnormal* if $g \in \langle H, H^g \rangle$ for every $g \in G$
(Kourovka Problem 19.74).
-/
def IsAbnormal {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ g : G, g ∈ H ⊔ H.map (MulAut.conj g).toMonoidHom

/--
Let $\mathfrak{F}$ be a Fitting class of finite soluble groups which contains every finite soluble
group $G = AB$, where $A$ and $B$ are abnormal subgroups of $G$ belonging to $\mathfrak{F}$.
Is $\mathfrak{F}$ a formation?

This was answered affirmatively by [Nilradical's December 13 result
record](https://nilradical.ai/results/kourovka-18-29/), whose pinned Lean theorem covers the same
hypotheses and conclusion.
-/
@[category research solved, question, AMS 20]
theorem kourovka_18_29 :
    ∀ F : GroupClass, IsFittingClass F →
      (∀ (G : Type) [Group G], F G → Group.IsSolvable G) →
      (∀ (G : Type) [Group G], Finite G → Group.IsSolvable G →
        ∀ A B : Subgroup G, IsAbnormal A → IsAbnormal B → F A → F B →
          (A : Set G) * (B : Set G) = Set.univ → F G) →
      IsFormation F := by
  sorry

/-- Every group is an abnormal subgroup of itself. -/
@[category test, AMS 20]
theorem isAbnormal_top (G : Type*) [Group G] : IsAbnormal (⊤ : Subgroup G) := by
  intro g
  simp

end Kourovka.«18.29»
