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
# Ivanov's conjecture on virtual first Betti numbers

Let $\Sigma_{g,n}$ be a compact orientable surface of genus $g$ with $n$ marked points or boundary
components, and let $\mathrm{Mod}(\Sigma_{g,n})$ be its mapping class group. Ivanov's conjecture
asserts that if $g \ge 3$, then every finite-index subgroup has finite abelianization. Equivalently,
no finite-index subgroup admits a nontrivial homomorphism to $\mathbb{Z}$.

The conjecture fails for $g \le 2$: $\mathrm{Mod}(\Sigma_1) \cong \mathrm{SL}_2(\mathbb{Z})$ is
virtually free, and $\mathrm{Mod}(\Sigma_2)$ has finite-index subgroups with infinite
abelianization. For $g \ge 3$ the mapping class group itself is perfect, and finite-index
subgroups containing the Torelli group or the Johnson kernel have finite abelianization. A
November 2026 preprint of Fu claims a counterexample for genus $3$ with one marked point. A
December 2026 preprint of Holden reduces the remaining question to handlebody groups and states
that the closed genus-$3$ case remains open.

*References:*
- [Iv06] N. V. Ivanov, *Fifteen problems about the mapping class groups*, Problems on Mapping
  Class Groups and Related Topics, Proc. Sympos. Pure Math. **74**, AMS, 2006, 71–80.
- [Po78] J. Powell, *Two theorems on the mapping class group of a surface*, Proc. Amer. Math.
  Soc. **68** (1978), 347–350.
- [Pu12] A. Putman, *A note on the abelianizations of finite-index subgroups of the mapping class
  group*, Proc. Amer. Math. Soc. **138** (2010), 753–758.
- [PW13] A. Putman and B. Wieland, *Abelian quotients of subgroups of the mapping class group and
  higher Prym representations*, J. Lond. Math. Soc. (2) **88** (2013), 79–96.
- [Fu26] Y. Fu, *On the (in)finiteness of fixed characters in genus $3$*, 2026.
  arXiv:2611.06357.
- [Ho26] A. Holden, *Virtual abelianizations of mapping class groups via handlebody groups*, 2026.
  arXiv:2612.34845.
-/

@[expose] public section

namespace IvanovVirtualBettiConjecture

/-- A group has finite abelianization. -/
def HasFiniteAbelianization (G : Type*) [Group G] : Prop :=
  Finite (Group.Abelianization G)

/-- Every finite-index subgroup has finite abelianization. -/
def HasVanishingVirtualFirstBetti (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FiniteIndex → HasFiniteAbelianization H

/-- Every homomorphism to $\mathbb{Z}$ is trivial. -/
def HasNoNontrivialIntHom (G : Type*) [Group G] : Prop :=
  ∀ f : G →* Multiplicative ℤ, f = 1

/-- Mapping class group data for a surface of genus `g` with `n` marked points. -/
structure MappingClassGroupData where
  /-- The genus. -/
  g : ℕ
  /-- The number of marked points or boundary components. -/
  n : ℕ
  /-- The mapping class group. -/
  Mod : Type
  [groupMod : Group Mod]
  [fgMod : Group.FG Mod]

attribute [instance] MappingClassGroupData.groupMod MappingClassGroupData.fgMod

/-- Every finite group has finite abelianization. -/
@[category test, AMS 20 57]
theorem hasFiniteAbelianization_of_finite (G : Type*) [Group G] [Finite G] :
    HasFiniteAbelianization G := by
  dsimp [HasFiniteAbelianization]
  infer_instance

/-- Every finite group has vanishing virtual first Betti number. -/
@[category test, AMS 20 57]
theorem hasVanishingVirtualFirstBetti_of_finite (G : Type*) [Group G] [Finite G] :
    HasVanishingVirtualFirstBetti G := by
  intro H _
  have : Finite H := inferInstance
  exact hasFiniteAbelianization_of_finite H

/-- A finite subgroup of $\mathbb{Z}$ is trivial. -/
@[category API, AMS 20 57]
theorem finite_subgroup_multiplicative_int_eq_bot
    (H : Subgroup (Multiplicative ℤ)) [Finite H] : H = ⊥ := by
  ext x
  constructor
  · intro hx
    have hfin : IsOfFinOrder (⟨x, hx⟩ : H) := isOfFinOrder_of_finite _
    obtain ⟨n, hn, hpow⟩ := hfin.exists_pow_eq_one
    have hxpow : x ^ n = 1 := congrArg Subtype.val hpow
    have hmul : n • Multiplicative.toAdd x = 0 := by
      have hto := congrArg Multiplicative.toAdd hxpow
      rwa [toAdd_pow, toAdd_one] at hto
    have hmul' : (n : ℤ) * Multiplicative.toAdd x = 0 := by
      simpa [nsmul_eq_mul] using hmul
    have hx0 : Multiplicative.toAdd x = 0 :=
      (mul_eq_zero.mp hmul').resolve_left (by exact_mod_cast hn.ne')
    exact Multiplicative.toAdd.injective (by simpa using hx0)
  · intro hx
    simp_all

/-- If a group has finite abelianization, then every homomorphism to $\mathbb{Z}$ is trivial. -/
@[category test, AMS 20 57]
theorem hom_int_trivial_of_hasFiniteAbelianization {G : Type*} [Group G]
    (hG : HasFiniteAbelianization G) (f : G →* Multiplicative ℤ) : f = 1 := by
  have : Finite (Group.Abelianization G) := hG
  let f' : Group.Abelianization G →* Multiplicative ℤ := Group.Abelianization.lift f
  have hrange : Finite f'.range := Finite.of_surjective f'.rangeRestrict f'.rangeRestrict_surjective
  have hbot : f'.range = ⊥ := finite_subgroup_multiplicative_int_eq_bot f'.range
  ext x
  have hx : f x ∈ f'.range := ⟨Group.Abelianization.of x, Group.Abelianization.lift_apply_of f x⟩
  have : f x = 1 := by
    simpa [hbot] using hx
  simpa using this

/-- The infinite cyclic group does not have vanishing virtual first Betti number. -/
@[category test, AMS 20 57]
theorem not_hasVanishingVirtualFirstBetti_int :
    ¬ HasVanishingVirtualFirstBetti (Multiplicative ℤ) := by
  intro h
  have htop : HasFiniteAbelianization (⊤ : Subgroup (Multiplicative ℤ)) :=
    h ⊤ inferInstance
  have : Finite (Group.Abelianization (⊤ : Subgroup (Multiplicative ℤ))) := htop
  let e := Group.Abelianization.equivOfComm (H := (⊤ : Subgroup (Multiplicative ℤ)))
  have : Finite (⊤ : Subgroup (Multiplicative ℤ)) :=
    Finite.of_equiv _ e.symm.toEquiv
  have : Infinite (⊤ : Subgroup (Multiplicative ℤ)) :=
    Infinite.of_injective
      (fun n : ℤ => (⟨Multiplicative.ofAdd n, Subgroup.mem_top _⟩ :
        (⊤ : Subgroup (Multiplicative ℤ))))
      fun a b hab => by
        simpa using congrArg
          (fun x : (⊤ : Subgroup (Multiplicative ℤ)) => Multiplicative.toAdd x.1) hab
  exact not_finite (⊤ : Subgroup (Multiplicative ℤ))

/-- Vanishing of the virtual first Betti number passes to finite-index subgroups. -/
@[category test, AMS 20 57]
theorem hasVanishingVirtualFirstBetti_subgroup {G : Type*} [Group G]
    (hG : HasVanishingVirtualFirstBetti G) (H : Subgroup G) [H.FiniteIndex] :
    HasVanishingVirtualFirstBetti H := by
  intro K hK
  have hKindex : K.index ≠ 0 := hK.index_ne_zero
  have hHindex : H.index ≠ 0 := Subgroup.index_ne_zero
  have hmap : (K.map H.subtype).FiniteIndex := by
    refine ⟨?_⟩
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hKindex hHindex
  have hfin : HasFiniteAbelianization (K.map H.subtype) := hG _ hmap
  have : Finite (Group.Abelianization (K.map H.subtype)) := hfin
  let e : K ≃* K.map H.subtype :=
    Subgroup.equivMapOfInjective K H.subtype H.subtype_injective
  exact Finite.of_equiv _ e.abelianizationCongr.symm.toEquiv

/--
Ivanov's conjecture. For a surface of genus at least $3$, every finite-index subgroup of the
mapping class group has finite abelianization.
-/
@[category research open, AMS 20 57]
theorem ivanov_virtual_betti_conjecture (M : MappingClassGroupData) (_hg : 3 ≤ M.g) :
    HasVanishingVirtualFirstBetti M.Mod := by
  sorry

end IvanovVirtualBettiConjecture
