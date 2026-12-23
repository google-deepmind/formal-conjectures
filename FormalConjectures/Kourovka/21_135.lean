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
# Problem 21.135

by A. V. Vasil'ev

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.135.
-/

@[expose] public section

open CategoryTheory

namespace Kourovka.«21.135»

/--
The number of irreducible complex characters of $G$ of degree $d$, counted with multiplicity.
An irreducible character is the character of a simple object of `FDRep ℂ G`, and two such
objects give the same character exactly when they are isomorphic, so we count isomorphism
classes of simple objects of dimension $d$. The collection of these numbers for all $d$ is the
totality $\chi_1(G)$ of the degrees of all irreducible complex characters of $G$ with allowance
for their multiplicities.
-/
noncomputable def degreeMultiplicity (G : Type) [Group G] (d : ℕ) : ℕ :=
  (Quotient.mk (isIsomorphicSetoid (FDRep ℂ G)) ''
    {V : FDRep ℂ G | Simple V ∧ Module.finrank ℂ V = d}).ncard

/--
The trivial one-dimensional complex representation of $G$.
-/
noncomputable def trivRep (G : Type) [Group G] : FDRep ℂ G :=
  FDRep.of (Representation.trivial ℂ G ℂ)

@[category API, AMS 20]
lemma trivRep_ρ (G : Type) [Group G] (g : G) :
    ((forget₂ (FDRep ℂ G) (Rep.{0, 0, 0} ℂ G)).obj (trivRep G)).ρ g = 1 := rfl

/-- The endomorphisms of the trivial representation are exactly the linear endomorphisms of
$\mathbb{C}$. -/
@[category API, AMS 20]
noncomputable def trivRepEndEquiv (G : Type) [Group G] :
    (trivRep G ⟶ trivRep G) ≃ₗ[ℂ] (ℂ →ₗ[ℂ] ℂ) :=
  (FDRep.forget₂HomLinearEquiv _ _).symm ≪≫ₗ Rep.homLinearEquiv _ _ ≪≫ₗ
  { toFun := fun f => f.toLinearMap
    invFun := fun f => ⟨f, fun g => by
      rw [trivRep_ρ]
      ext
      simp
      rfl⟩
    left_inv := fun f => rfl
    right_inv := fun f => rfl
    map_add' := fun f g => rfl
    map_smul' := fun c f => rfl }

/-- The trivial representation of a finite group is irreducible. -/
@[category test, AMS 20]
theorem simple_trivRep (G : Type) [Group G] [Finite G] : Simple (trivRep G) := by
  rw [FDRep.simple_iff_end_is_rank_one, (trivRepEndEquiv G).finrank_eq, Module.finrank_linearMap]
  simp


/-- Every linear endomorphism of $\mathbb{C}$ is multiplication by a scalar. -/
@[category API, AMS 20]
lemma end_complex_eq_smul_id (T : ℂ →ₗ[ℂ] ℂ) : T = T 1 • LinearMap.id := by
  apply LinearMap.ext
  intro z
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  conv_lhs => rw [show z = z • (1 : ℂ) by simp]
  rw [map_smul, smul_eq_mul, mul_comm]


/-- On a trivial group, every element acts as the identity in every representation. -/
@[category API, AMS 20]
lemma rho_eq_one_of_subsingleton {G : Type} [Group G] [Subsingleton G] (V : FDRep ℂ G) (g : G) :
    ((forget₂ (FDRep ℂ G) (Rep.{0, 0, 0} ℂ G)).obj V).ρ g = 1 := by
  rw [Subsingleton.elim g 1, map_one]

/-- On a trivial group, the endomorphisms of a representation are all linear endomorphisms. -/
@[category API, AMS 20]
noncomputable def endEquivOfSubsingleton {G : Type} [Group G] [Subsingleton G]
    (V : FDRep ℂ G) : (V ⟶ V) ≃ₗ[ℂ] (V →ₗ[ℂ] V) :=
  (FDRep.forget₂HomLinearEquiv _ _).symm ≪≫ₗ Rep.homLinearEquiv _ _ ≪≫ₗ
  { toFun := fun f => f.toLinearMap
    invFun := fun f => ⟨f, fun g => by
      rw [rho_eq_one_of_subsingleton V g]
      ext
      simp
      rfl⟩
    left_inv := fun f => rfl
    right_inv := fun f => rfl
    map_add' := fun f g => rfl
    map_smul' := fun c f => rfl }

/-- Every simple complex representation of a trivial group is one-dimensional. -/
@[category test, AMS 20]
theorem finrank_eq_one_of_simple_of_subsingleton {G : Type} [Group G] [Subsingleton G]
    [Finite G] (V : FDRep ℂ G) [Simple V] : Module.finrank ℂ V = 1 := by
  have h := CategoryTheory.finrank_endomorphism_simple_eq_one ℂ V
  rw [(endEquivOfSubsingleton V).finrank_eq, Module.finrank_linearMap] at h
  have hle : Module.finrank ℂ V ≤ Module.finrank ℂ V * Module.finrank ℂ V := Nat.le_mul_self _
  have hpos : 0 < Module.finrank ℂ V * Module.finrank ℂ V := h ▸ Nat.one_pos
  have : 0 < Module.finrank ℂ V := Nat.pos_of_mul_pos_left hpos
  nlinarith


/-- On a trivial group, every linear map between representations is equivariant. -/
@[category API, AMS 20]
noncomputable def homOfLinearMapOfSubsingleton {G : Type} [Group G] [Subsingleton G]
    (V W : FDRep ℂ G) (f : V →ₗ[ℂ] W) : V ⟶ W :=
  (FDRep.forget₂HomLinearEquiv V W) ((Rep.homLinearEquiv _ _).symm ⟨f, fun g => by
      rw [rho_eq_one_of_subsingleton V g, rho_eq_one_of_subsingleton W g]
      ext
      simp
      rfl⟩)

/-- Any two simple complex representations of a trivial group are isomorphic. -/
@[category test, AMS 20]
theorem nonempty_iso_of_simple_of_subsingleton {G : Type} [Group G] [Subsingleton G]
    [Finite G] (V W : FDRep ℂ G) [Simple V] [Simple W] : Nonempty (V ≅ W) := by
  have hV := finrank_eq_one_of_simple_of_subsingleton V
  have hW := finrank_eq_one_of_simple_of_subsingleton W
  let e : V ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq _ _ (hV.trans hW.symm)
  refine ⟨Action.mkIso (LinearEquiv.toFGModuleCatIso e) (fun g => ?_)⟩
  obtain rfl : g = 1 := Subsingleton.elim g 1
  simp


/-- A trivial group has exactly one irreducible complex character of degree $1$. -/
@[category test, AMS 20]
theorem degreeMultiplicity_one_of_subsingleton (G : Type) [Group G] [Subsingleton G] [Finite G] :
    degreeMultiplicity G 1 = 1 := by
  have hsimple : Simple (trivRep G) := simple_trivRep G
  have hmem : trivRep G ∈ {V : FDRep ℂ G | Simple V ∧ Module.finrank ℂ V = 1} :=
    ⟨hsimple, Module.finrank_self ℂ⟩
  rw [degreeMultiplicity, Set.ncard_eq_one]
  refine ⟨Quotient.mk _ (trivRep G), ?_⟩
  ext q
  simp only [Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨V, ⟨hVs, -⟩, rfl⟩
    apply Quotient.sound
    exact nonempty_iso_of_simple_of_subsingleton V (trivRep G)
  · rintro rfl
    exact ⟨_, hmem, rfl⟩

/-- A trivial group has no irreducible complex character of degree $d \ne 1$. -/
@[category test, AMS 20]
theorem degreeMultiplicity_ne_one_of_subsingleton (G : Type) [Group G] [Subsingleton G]
    [Finite G] {d : ℕ} (hd : d ≠ 1) : degreeMultiplicity G d = 0 := by
  have hempty : {V : FDRep ℂ G | Simple V ∧ Module.finrank ℂ V = d} = ∅ := by
    ext V
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hVs, hdim⟩
    exact hd (hdim ▸ finrank_eq_one_of_simple_of_subsingleton V)
  rw [degreeMultiplicity, hempty, Set.image_empty, Set.ncard_empty]

/--
For a finite group $G$, let $\chi_1(G)$ denote the totality of the degrees of all irreducible
complex characters of $G$ with allowance for their multiplicities. Suppose that $H$ is a finite
group with $\chi_1(H) = \chi_1(G)$. If $G$ has trivial solvable radical, must $H$ also have
trivial solvable radical?

The solvable radical of a finite group is its largest solvable normal subgroup; it is trivial
exactly when the group has no nontrivial solvable normal subgroup.
-/
@[category research open, question, AMS 20]
theorem kourovka_21_135 :
    ∀ (G : Type) (_ : Group G) (_ : Finite G),
      (∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) →
      ∀ (H : Type) (_ : Group H) (_ : Finite H),
        (∀ d : ℕ, degreeMultiplicity H d = degreeMultiplicity G d) →
        ∀ N : Subgroup H, N.Normal → Group.IsSolvable N → N = ⊥ := by
  sorry

end Kourovka.«21.135»
