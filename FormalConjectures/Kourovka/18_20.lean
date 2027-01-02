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
# Conjecture 18.20

by V. A. Belonogov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.20.
-/

@[expose] public section

namespace Kourovka.«18.20»

open CategoryTheory

/--
Two complex-valued functions $\varphi$ and $\psi$ on a group $G$ are proportional on a set $S$
if there is a nonzero constant $c \in \mathbb{C}$ such that $\varphi(g) = c \cdot \psi(g)$ for all
$g \in S$.
-/
def ProportionalOn {G : Type} (φ ψ : G → ℂ) (S : Set G) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ g ∈ S, φ g = c * ψ g

/--
A subset $M$ of a group $G$ is normal if it is a union of conjugacy classes of $G$.
-/
def IsNormalSubset {G : Type} [Group G] (M : Set G) : Prop :=
  ∀ g ∈ M, ∀ h : G, h * g * h⁻¹ ∈ M

/--
Characters $\varphi$ and $\psi$ of a finite group $G$ are said to be semiproportional if they
are not proportional and there is a normal subset $M$ of $G$ such that $\varphi|_M$ is
proportional to $\psi|_M$ and $\varphi|_{G \setminus M}$ is proportional to $\psi|_{G \setminus M}$.
-/
def Semiproportional {G : Type} [Group G] (φ ψ : G → ℂ) : Prop :=
  ¬ ProportionalOn φ ψ Set.univ ∧
    ∃ M : Set G, IsNormalSubset M ∧ ProportionalOn φ ψ M ∧ ProportionalOn φ ψ Mᶜ

/--
The character of a finite-dimensional complex representation of $G$.
-/
noncomputable def char {G : Type} [Group G] (V : FDRep ℂ G) : G → ℂ :=
  fun g ↦ V.character g

/--
Conjecture: If $\varphi$ and $\psi$ are semiproportional irreducible characters of a finite
group, then $\varphi(1) = \psi(1)$.

Irreducible characters are the characters of simple objects of FDRep ℂ G, and the degree
$\varphi(1)$ is the dimension of the representation.
-/
@[category research open, AMS 20]
theorem kourovka_18_20 :
    ∀ (G : Type) (_ : Group G) (_ : Finite G) (V W : FDRep ℂ G) (_ : Simple V) (_ : Simple W),
      Semiproportional (char V) (char W) →
        Module.finrank ℂ V = Module.finrank ℂ W := by
  sorry

/-- The trivial one-dimensional complex representation of $G$. -/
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

/-- The sign representation of $S_3$ on $\mathbb{C}$. -/
noncomputable def signRep : FDRep ℂ (Equiv.Perm (Fin 3)) :=
  FDRep.of
    { toFun := fun g ↦ ((Equiv.Perm.sign g : ℤ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      map_one' := by simp [Module.End.one_eq_id]
      map_mul' := fun g h ↦ by
        ext
        simp [mul_comm] }

@[category API, AMS 20]
theorem signRep_character (g : Equiv.Perm (Fin 3)) :
    (signRep.character g) = ((Equiv.Perm.sign g : ℤ) : ℂ) := by
  show LinearMap.trace ℂ ℂ (((Equiv.Perm.sign g : ℤ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) = _
  rw [map_smul, LinearMap.trace_id]
  simp

@[category API, AMS 20]
theorem trivRep_character (G : Type) [Group G] (g : G) : (trivRep G).character g = 1 := by
  show LinearMap.trace ℂ ℂ (1 : ℂ →ₗ[ℂ] ℂ) = 1
  simp

/-- The endomorphisms of the sign representation are the linear endomorphisms of
$\mathbb{C}$. -/
@[category API, AMS 20]
noncomputable def signRepEndEquiv :
    (signRep ⟶ signRep) ≃ₗ[ℂ] (ℂ →ₗ[ℂ] ℂ) :=
  (FDRep.forget₂HomLinearEquiv _ _).symm ≪≫ₗ Rep.homLinearEquiv _ _ ≪≫ₗ
  { toFun := fun f => f.toLinearMap
    invFun := fun f => ⟨f, fun g => by
      apply LinearMap.ext
      intro y
      exact LinearMap.map_smul f _ _⟩
    left_inv := fun f => rfl
    right_inv := fun f => rfl
    map_add' := fun f g => rfl
    map_smul' := fun c f => rfl }

/-- The sign representation of $S_3$ is irreducible. -/
@[category test, AMS 20]
theorem simple_signRep : Simple signRep := by
  rw [FDRep.simple_iff_end_is_rank_one, signRepEndEquiv.finrank_eq, Module.finrank_linearMap]
  simp

/-- The alternating group $A_3 \subseteq S_3$ is a normal subset. -/
@[category API, AMS 20]
theorem isNormalSubset_even :
    IsNormalSubset {g : Equiv.Perm (Fin 3) | Equiv.Perm.sign g = 1} := by
  intro g hg h
  simp only [Set.mem_ofPred_eq] at hg ⊢
  rw [map_mul, map_mul, map_inv, hg]
  simp

/--
Sanity check: the trivial character and the sign character of $S_3$ are semiproportional
irreducible characters (with $M = A_3$), and both have degree $1$.
-/
@[category test, AMS 20]
theorem sign_semiproportional_trivial :
    Semiproportional (char (trivRep (Equiv.Perm (Fin 3)))) (char signRep) ∧
      Module.finrank ℂ (trivRep (Equiv.Perm (Fin 3))) = Module.finrank ℂ signRep := by
  constructor
  · constructor
    · rintro ⟨c, _, hc⟩
      have h1 := hc 1 (Set.mem_univ _)
      have h2 := hc (Equiv.swap 0 1) (Set.mem_univ _)
      simp only [char, trivRep_character, signRep_character] at h1 h2
      rw [Equiv.Perm.sign_swap (by decide)] at h2
      simp at h2
      rw [h1] at h2
      simp only [map_one, Units.val_one, Int.cast_one, mul_one] at h1 h2
      rw [← h1] at h2
      norm_num at h2
    · refine ⟨{g : Equiv.Perm (Fin 3) | Equiv.Perm.sign g = 1}, isNormalSubset_even, ⟨1, one_ne_zero, ?_⟩,
        ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_⟩⟩
      · intro g hg
        simp only [Set.mem_ofPred_eq] at hg
        simp [char, trivRep_character, signRep_character, hg]
      · intro g hg
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hg
        have : Equiv.Perm.sign g = -1 := Int.units_eq_one_or _ |>.resolve_left hg
        simp [char, trivRep_character, signRep_character, this]
  · rfl

end Kourovka.«18.20»
