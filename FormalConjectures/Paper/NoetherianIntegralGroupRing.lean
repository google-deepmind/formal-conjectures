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
# Noetherian integral group rings

Ivanov asked whether there exists a group that is not almost polycyclic and whose integral group
ring is Noetherian. Hall proved that the integral group ring of a polycyclic-by-finite group is
Noetherian. The converse is the content of the question. A December 2026 paper still calls it a
famous old question and records that polycyclic-by-finite groups remain the only known groups
with Noetherian group algebras.

A group is polycyclic if it has a finite subnormal series with cyclic factors. It is almost
polycyclic if it has a polycyclic subgroup of finite index. The integral group ring is
`MonoidAlgebra ℤ G`. Mathlib's `IsNoetherianRing` means that every left ideal is finitely
generated. For a group ring, left and right Noetherianity are equivalent, because inversion
induces an anti-automorphism.

*References:*
- [Kou] E. I. Khukhro and V. D. Mazurov, eds., *The Kourovka Notebook*, 21st ed., 2026.
  arXiv:1401.0300v52. Problem 11.39.
- [Hal54] P. Hall, *Finiteness conditions for soluble groups*, Proc. London Math. Soc. **4**
  (1954), 419–436.
- [BBS26] J. P. Bell, K. A. Brown and J. T. Stafford, *Pointed Hopf algebras, the Dixmier–Moeglin
  equivalence and Noetherian group algebras*, 2026. arXiv:2507.23730.
-/

@[expose] public section

namespace NoetherianIntegralGroupRing

/-- A group is polycyclic if it has a finite subnormal series with cyclic factors. -/
def IsPolycyclic (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (H : Fin (n + 1) → Subgroup G),
    H 0 = ⊤ ∧
      H (Fin.last n) = ⊥ ∧
        ∀ i : Fin n,
          ∃ _hle : H i.succ ≤ H i.castSucc,
            ∃ _hN : ((H i.succ).subgroupOf (H i.castSucc)).Normal,
              IsCyclic (H i.castSucc ⧸ (H i.succ).subgroupOf (H i.castSucc))

/-- A group is almost polycyclic if it has a polycyclic subgroup of finite index. -/
def IsAlmostPolycyclic (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsPolycyclic H

/-- The integral group ring `ℤ[G]`. -/
abbrev IntegralGroupRing (G : Type*) [Group G] :=
  MonoidAlgebra ℤ G

/-- The one-step series `G ≥ 1` witnesses that a cyclic group is polycyclic. -/
@[category API, AMS 16 20]
theorem isPolycyclic_of_isCyclic (G : Type*) [Group G] [IsCyclic G] : IsPolycyclic G := by
  refine ⟨1, fun i => if i.val = 0 then (⊤ : Subgroup G) else ⊥, ?_, ?_, ?_⟩
  · simp
  · simp [Fin.last]
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    refine ⟨bot_le, inferInstance, ?_⟩
    let e₁ :
        (↥(⊤ : Subgroup G) ⧸ (⊥ : Subgroup G).subgroupOf (⊤ : Subgroup G)) ≃*
          (↥(⊤ : Subgroup G) ⧸ (⊥ : Subgroup (↥(⊤ : Subgroup G)))) :=
      QuotientGroup.quotientMulEquivOfEq (by simp [Subgroup.bot_subgroupOf])
    let e := e₁.trans (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
    exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective

/-- The trivial group is polycyclic. -/
@[category test, AMS 16 20]
theorem isPolycyclic_of_subsingleton (G : Type*) [Group G] [Subsingleton G] : IsPolycyclic G :=
  isPolycyclic_of_isCyclic G

/-- Every cyclic group is polycyclic. -/
@[category test, AMS 16 20]
theorem isPolycyclic_cyclic (G : Type*) [Group G] [IsCyclic G] : IsPolycyclic G :=
  isPolycyclic_of_isCyclic G

/-- The infinite cyclic group is polycyclic. -/
@[category test, AMS 16 20]
theorem isPolycyclic_multiplicative_int : IsPolycyclic (Multiplicative ℤ) :=
  isPolycyclic_of_isCyclic _

/-- Every finite group is almost polycyclic. -/
@[category test, AMS 16 20]
theorem isAlmostPolycyclic_of_finite (G : Type*) [Group G] [Finite G] : IsAlmostPolycyclic G :=
  ⟨⊥, (Subgroup.finiteIndex_bot_iff).2 inferInstance,
    isPolycyclic_of_subsingleton (⊥ : Subgroup G)⟩

/-- The integral group ring of a finite group is Noetherian. -/
@[category test, AMS 16 20]
theorem isNoetherianRing_integralGroupRing_of_finite (G : Type*) [Group G] [Finite G] :
    IsNoetherianRing (IntegralGroupRing G) := by
  have : Module.Finite ℤ (IntegralGroupRing G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℤ)
  exact IsNoetherianRing.of_finite ℤ (IntegralGroupRing G)

/--
Kourovka Notebook Problem 11.39. Does there exist a group that is not almost polycyclic and
whose integral group ring is Noetherian?
-/
@[category research open, question, AMS 16 20]
theorem kourovka_11_39 :
    ∃ (G : Type) (_ : Group G),
      ¬ IsAlmostPolycyclic G ∧ IsNoetherianRing (IntegralGroupRing G) := by
  sorry

end NoetherianIntegralGroupRing
