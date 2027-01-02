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
# Kourovka Problem 17.38

by A. F. Vasiliev and L. A. Shemetkov

A formation `𝔉` is called radical in a class `ℌ` if `𝔉 ⊆ ℌ` and in every `ℌ`-group the product
of any two normal `𝔉`-subgroups belongs to `𝔉`.

Let `𝔐` be the class of all saturated hereditary formations of finite groups such that the
formation of all finite supersoluble groups is radical in every element of `𝔐`.
Is it true that `𝔐` has the largest (by inclusion) element?

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 17.38.
-/

@[expose] public section

namespace Kourovka.«17.38»

/-- A finite group, bundled with its group structure. -/
structure FiniteGrp where
  carrier : Type
  group : Group carrier
  finite : Finite carrier

attribute [instance] FiniteGrp.group FiniteGrp.finite

/-- Two bundled finite groups are isomorphic. -/
def Iso (G H : FiniteGrp) : Prop :=
  Nonempty (G.carrier ≃* H.carrier)

/-- A class of finite groups, closed under isomorphism. -/
structure GroupClass where
  mem : FiniteGrp → Prop
  iso_closed : ∀ G H, Iso G H → mem G → mem H

/-- The quotient of a finite group by a normal subgroup. -/
def quotient (G : FiniteGrp) (N : Subgroup G.carrier) [N.Normal] : FiniteGrp where
  carrier := G.carrier ⧸ N
  group := inferInstance
  finite := inferInstance

/-- A subgroup of a finite group, bundled. -/
def subgroup (G : FiniteGrp) (H : Subgroup G.carrier) : FiniteGrp where
  carrier := H
  group := inferInstance
  finite := inferInstance

/-- A formation is closed under quotients and under intersections of kernels. -/
def IsFormation (F : GroupClass) : Prop :=
  (∀ (G : FiniteGrp) (N : Subgroup G.carrier) [N.Normal], F.mem G → F.mem (quotient G N)) ∧
  (∀ (G : FiniteGrp) (N M : Subgroup G.carrier) [N.Normal] [M.Normal],
    F.mem (quotient G N) → F.mem (quotient G M) → F.mem (quotient G (N ⊓ M)))

/-- A hereditary class is closed under subgroups. -/
def IsHereditary (F : GroupClass) : Prop :=
  ∀ (G : FiniteGrp) (H : Subgroup G.carrier), F.mem G → F.mem (subgroup G H)

/-- A formation is saturated if `G / Φ(G)` in the class implies `G` is in the class. -/
def IsSaturated (F : GroupClass) : Prop :=
  ∀ G : FiniteGrp, F.mem (quotient G (frattini G.carrier)) → F.mem G

/-- A finite group is supersoluble if it has a normal series with cyclic factors.
The series is a finite chain of normal subgroups of `G`. -/
def IsSupersoluble (G : FiniteGrp) : Prop :=
  ∃ n : ℕ, ∃ s : Fin (n + 1) → Subgroup G.carrier,
    s 0 = ⊥ ∧ s (Fin.last n) = ⊤ ∧
    (∀ i, (s i).Normal) ∧
    (∀ i : Fin n, s i.castSucc ≤ s i.succ) ∧
    (∀ i : Fin n, ∃ _ : ((s i.castSucc).subgroupOf (s i.succ)).Normal,
      IsCyclic (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)))

/-- The formation of all finite supersoluble groups is radical in `H`:
every supersoluble group belongs to `H`, and in every `H`-group the product of any two
normal supersoluble subgroups is supersoluble. -/
def SupersolubleRadicalIn (H : GroupClass) : Prop :=
  (∀ G : FiniteGrp, IsSupersoluble G → H.mem G) ∧
  (∀ (G : FiniteGrp), H.mem G →
    ∀ (A B : Subgroup G.carrier) [A.Normal] [B.Normal],
      IsSupersoluble (subgroup G A) → IsSupersoluble (subgroup G B) →
        IsSupersoluble (subgroup G (A ⊔ B)))

/-- Membership in the class `𝔐` of Problem 17.38. -/
def InM (H : GroupClass) : Prop :=
  IsFormation H ∧ IsSaturated H ∧ IsHereditary H ∧ SupersolubleRadicalIn H

/--
**Kourovka 17.38.**

Does the class of all saturated hereditary formations in which the finite supersoluble
groups form a radical formation have a largest element under inclusion?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_38 :
    ∃ M : GroupClass, InM M ∧ ∀ H : GroupClass, InM H → ∀ G : FiniteGrp, H.mem G → M.mem G := by
  sorry

/-- Isomorphism of bundled finite groups is reflexive. -/
@[category test, AMS 20]
theorem iso_refl (G : FiniteGrp) : Iso G G :=
  ⟨MulEquiv.refl _⟩

/-- The trivial subgroup is normal. -/
@[category test, AMS 20]
theorem bot_normal (G : FiniteGrp) : (⊥ : Subgroup G.carrier).Normal :=
  inferInstance

/-- The join of a subgroup with itself is itself. -/
@[category test, AMS 20]
theorem sup_self (G : FiniteGrp) (A : Subgroup G.carrier) : A ⊔ A = A :=
  sup_idem A

end Kourovka.«17.38»
