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
# Kourovka Notebook Problem 21.70

by D. Kielak

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.70.
-/

@[expose] public section

namespace Kourovka.«21.70»

/-- The augmentation homomorphism $\varepsilon : R[G] \to R$ sending $\sum r_g g \mapsto \sum r_g$.
-/
noncomputable def augmentation (R : Type*) [CommRing R] (G : Type*) [Group G] :
    MonoidAlgebra R G →+* R :=
  (MonoidAlgebra.lift R R G (1 : G →* R)).toRingHom

/-- The trivial $R[G]$-module structure on $R$ induced by the augmentation homomorphism. -/
def TrivialRGModule (R : Type*) (_G : Type*) : Type _ := R

instance (R : Type*) [CommRing R] (G : Type*) [Group G] :
    AddCommGroup (TrivialRGModule R G) :=
  inferInstanceAs (AddCommGroup R)

noncomputable instance (R : Type*) [CommRing R] (G : Type*) [Group G] :
    Module (MonoidAlgebra R G) (TrivialRGModule R G) :=
  Module.compHom R (augmentation R G)

/-- The canonical $R$-algebra anti-involution on $R[G]$ sending $g \mapsto g^{-1}$, used to turn
the right $R[G]$-module structure on $\mathrm{Hom}_{R[G]}(P, R[G])$ into a left $R[G]$-module
structure. -/
noncomputable def rgInvolution {R : Type*} [CommRing R] {G : Type*} [Group G]
    (x : MonoidAlgebra R G) : MonoidAlgebra R G :=
  MulOpposite.unop <|
    MonoidAlgebra.lift R (MonoidAlgebra R G)ᵐᵒᵖ G
      { toFun := fun g => MulOpposite.op (MonoidAlgebra.single g⁻¹ (1 : R))
        map_one' := by simp [MonoidAlgebra.one_def]
        map_mul' := fun g h => by
          simp [← MulOpposite.op_mul, MonoidAlgebra.single_mul_single, mul_inv_rev] } x

/-- The dual $R[G]$-homomorphism group $\mathrm{Hom}_{R[G]}(P, R[G])$. -/
abbrev DualHom (R : Type*) [CommRing R] (G : Type*) [Group G]
    (P : Type*) [AddCommGroup P] [Module (MonoidAlgebra R G) P] : Type _ :=
  P →ₗ[MonoidAlgebra R G] MonoidAlgebra R G

/-- Right multiplication on $R[G]$ by $\overline{x}$ turns $\mathrm{Hom}_{R[G]}(P, R[G])$ into a
left $R[G]$-module. -/
noncomputable def dualSmul {R : Type*} [CommRing R] {G : Type*} [Group G]
    {P : Type*} [AddCommGroup P] [Module (MonoidAlgebra R G) P]
    (x : MonoidAlgebra R G) (f : DualHom R G P) : DualHom R G P where
  toFun p := f p * rgInvolution x
  map_add' p q := by rw [map_add, add_mul]
  map_smul' r p := by
    simp only [LinearMap.map_smul, RingHom.id_apply, smul_eq_mul, mul_assoc]

/-- A group $G$ is an *orientable Poincaré duality group of dimension $n$ over a ring $R$* if
$G$ is of type $FP$ over $R$ (i.e., the trivial $R[G]$-module $R$ admits a finite-length
resolution by finitely generated projective $R[G]$-modules) and $H^i(G; R[G]) = 0$ for $i \ne n$,
while $H^n(G; R[G]) \cong R$ as an $R[G]$-module with the trivial action. -/
def IsOrientablePDGroup (R : Type) [CommRing R] (n : ℕ) (G : Type) [Group G] : Prop :=
  ∃ (P : ℕ → Type) (_ : ∀ k, AddCommGroup (P k)) (_ : ∀ k, Module (MonoidAlgebra R G) (P k))
    (m : ℕ) (aug : P 0 →ₗ[MonoidAlgebra R G] TrivialRGModule R G)
    (d : ∀ k, P (k + 1) →ₗ[MonoidAlgebra R G] P k),
      (∀ k, Module.Projective (MonoidAlgebra R G) (P k)) ∧
      (∀ k, Module.Finite (MonoidAlgebra R G) (P k)) ∧
      (∀ k > m, Subsingleton (P k)) ∧
      Function.Surjective aug ∧
      LinearMap.ker aug = LinearMap.range (d 0) ∧
      (∀ k, LinearMap.ker (d k) = LinearMap.range (d (k + 1))) ∧
      (let δ : ∀ k, DualHom R G (P k) →+ DualHom R G (P (k + 1)) := fun k =>
        { toFun := fun f => f.comp (d k)
          map_zero' := by ext p; simp
          map_add' := fun f g => by ext p; simp }
       (∀ k, k ≠ n →
         match k with
         | 0 => ∀ f : DualHom R G (P 0), δ 0 f = 0 → f = 0
         | j + 1 => ∀ f : DualHom R G (P (j + 1)),
             δ (j + 1) f = 0 → ∃ g : DualHom R G (P j), δ j g = f) ∧
       (match n with
        | 0 =>
          ∃ e : (δ 0).ker ≃+ TrivialRGModule R G,
            ∀ (x : MonoidAlgebra R G) (f : (δ 0).ker),
              e ⟨dualSmul x f.1, by
                change (dualSmul x f.1).comp (d 0) = 0
                apply LinearMap.ext; intro p
                change f.1 (d 0 p) * rgInvolution x = 0
                have hf : f.1 (d 0 p) = 0 := congrArg (fun h => h p) f.2
                rw [hf, zero_mul]⟩ = x • e f
        | j + 1 =>
          ∃ (q : (δ (j + 1)).ker →+ TrivialRGModule R G),
            Function.Surjective q ∧
            (∀ f : (δ (j + 1)).ker, q f = 0 ↔ ∃ g : DualHom R G (P j), δ j g = f.1) ∧
            (∀ (x : MonoidAlgebra R G) (f : (δ (j + 1)).ker),
              q ⟨dualSmul x f.1, by
                change (dualSmul x f.1).comp (d (j + 1)) = 0
                apply LinearMap.ext; intro p
                change f.1 (d (j + 1) p) * rgInvolution x = 0
                have hf : f.1 (d (j + 1) p) = 0 := congrArg (fun h => h p) f.2
                rw [hf, zero_mul]⟩ = x • q f)))

/--
If $G$ is an orientable Poincaré duality group of dimension $n$ over all fields, is $G$ an
orientable Poincaré duality group of dimension $n$ over the integers?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_70 :
    ∀ (n : ℕ) (G : Type) [Group G],
      (∀ (K : Type) [Field K], IsOrientablePDGroup K n G) →
        IsOrientablePDGroup ℤ n G := by
  sorry

end Kourovka.«21.70»
