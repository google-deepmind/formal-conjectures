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
# Finite products and the operators $\mathbf{H}$, $\mathbf{S}$, and $\mathbf{P}$ on metabelian groups

Kourovka Notebook Problem 21.17 asks whether $\mathbf{H}(\mathbf{S}(\mathbf{P}_f(\mathfrak{M})))$ is contained in
$\mathbf{S}(\mathbf{H}(\mathbf{P}(\mathbf{S}(\mathfrak{M}))))$ whenever $\mathfrak{M}$ is a class of metabelian groups.

A group is metabelian when its second derived subgroup is trivial. The operator $\mathbf{H}$ takes
homomorphic images, $\mathbf{S}$ takes isomorphic copies of subgroups, $\mathbf{P}$ takes unrestricted direct
products, and $\mathbf{P}_f$ takes finite direct products. Bergman proved that the operators
$\mathbf{HSP}$ and $\mathbf{SHPS}$ differ on classes of metabelian groups, and asked the finite-product
containment as Question 27. The class of groups and the product index types are both taken in
`Type 0`.

The December 2026 Kourovka Notebook lists Problem 21.17 with no solution comment. Bergman
still records the same question as open in August 2026.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 21.17.
- [Be89] G. M. Bergman, *HSP ≠ SHPS for metabelian groups, and related results*,
  Algebra Universalis **26** (1989), 267--283. Question 27.
- [Be26] G. M. Bergman, *Some questions for possible submission to the next Kourovka
  notebook*, arXiv:1904.04298v2, 2026. Question 18(i).
-/

@[expose] public section

namespace Kourovka.«21_17»

/-- A group is metabelian if its second derived subgroup is trivial. -/
def IsMetabelian (G : Type*) [Group G] : Prop :=
  Subgroup.derivedSeries G 2 = ⊥

/-- A class of groups assigns a truth value to each group. -/
abbrev GroupClass :=
  ∀ (G : Type) [Group G], Prop

/-- A class of groups is metabelian if every group in the class is metabelian. -/
def IsMetabelianClass (M : GroupClass) : Prop :=
  ∀ (G : Type) [Group G], M G → IsMetabelian G

/-- $\mathbf{H}(\mathfrak{X})$ is the class of homomorphic images of groups in $\mathfrak{X}$. -/
def HomImages (X : GroupClass) : GroupClass :=
  fun G => ∃ (H : Type) (_ : Group H), X H ∧ ∃ φ : H →* G, Function.Surjective φ

/-- $\mathbf{S}(\mathfrak{X})$ is the class of groups isomorphic to subgroups of groups in $\mathfrak{X}$. -/
def Subgroups (X : GroupClass) : GroupClass :=
  fun G => ∃ (H : Type) (_ : Group H), X H ∧ ∃ φ : G →* H, Function.Injective φ

/-- $\mathbf{P}(\mathfrak{X})$ is the class of groups isomorphic to unrestricted direct products of groups
in $\mathfrak{X}$. -/
def Products (X : GroupClass) : GroupClass :=
  fun G =>
    ∃ (ι : Type) (H : ι → Type) (_ : ∀ i, Group (H i)),
      (∀ i, X (H i)) ∧ Nonempty (G ≃* ∀ i, H i)

/-- $\mathbf{P}_f(\mathfrak{X})$ is the class of groups isomorphic to finite direct products of groups
in $\mathfrak{X}$. -/
def FiniteProducts (X : GroupClass) : GroupClass :=
  fun G =>
    ∃ (n : ℕ) (H : Fin n → Type) (_ : ∀ i, Group (H i)),
      (∀ i, X (H i)) ∧ Nonempty (G ≃* ∀ i, H i)

/-- Every commutative group is metabelian. -/
@[category test, AMS 20]
theorem isMetabelian_of_commGroup (G : Type*) [CommGroup G] : IsMetabelian G := by
  have h1 : Subgroup.derivedSeries G 1 = ⊥ := by
    rw [Subgroup.derivedSeries_one]
    exact commutator_eq_bot (G := G)
  rw [IsMetabelian, show 2 = 1 + 1 from rfl, Subgroup.derivedSeries_succ, h1,
    Subgroup.commutator_bot_left]

/-- A subgroup of a metabelian group is metabelian. -/
@[category test, AMS 20]
theorem isMetabelian_subgroup {G : Type*} [Group G] (hG : IsMetabelian G) (H : Subgroup G) :
    IsMetabelian H := by
  have hmap : (Subgroup.derivedSeries H 2).map H.subtype ≤ Subgroup.derivedSeries G 2 :=
    Subgroup.map_derivedSeries_le_derivedSeries H.subtype 2
  have hbot : (Subgroup.derivedSeries H 2).map H.subtype = ⊥ := by
    rw [hG] at hmap
    exact le_bot_iff.mp hmap
  exact (Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective).mp hbot

/-- A homomorphic image of a metabelian group is metabelian. -/
@[category test, AMS 20]
theorem isMetabelian_of_surjective {G G' : Type*} [Group G] [Group G'] (hG : IsMetabelian G)
    (φ : G →* G') (hφ : Function.Surjective φ) : IsMetabelian G' := by
  have hmap := Subgroup.map_derivedSeries_eq (f := φ) hφ 2
  rw [hG, Subgroup.map_bot] at hmap
  exact hmap.symm

/-- Every group in a class belongs to the class of its subgroups. -/
@[category test, AMS 20]
theorem mem_subgroups_of_mem {X : GroupClass} {G : Type} [Group G] (h : X G) :
    Subgroups X G :=
  ⟨G, inferInstance, h, MonoidHom.id G, Function.injective_id⟩

/-- Every group in a class belongs to the class of its homomorphic images. -/
@[category test, AMS 20]
theorem mem_homImages_of_mem {X : GroupClass} {G : Type} [Group G] (h : X G) :
    HomImages X G :=
  ⟨G, inferInstance, h, MonoidHom.id G, Function.surjective_id⟩

/--
If $\mathfrak{M}$ is a class of metabelian groups, must
$\mathbf{H}(\mathbf{S}(\mathbf{P}_f(\mathfrak{M})))$ be contained in $\mathbf{S}(\mathbf{H}(\mathbf{P}(\mathbf{S}(\mathfrak{M}))))$?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_17 :
    ∀ M : GroupClass, IsMetabelianClass M →
      ∀ (G : Type) [Group G],
        HomImages (Subgroups (FiniteProducts M)) G →
          Subgroups (HomImages (Products (Subgroups M))) G := by
  sorry

end Kourovka.«21_17»
