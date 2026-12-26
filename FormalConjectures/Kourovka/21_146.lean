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
# Conjecture 21.146

by M. C. B. Zaremsky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.146.
-/

@[expose] public section

namespace Kourovka.«21.146»

/-- The augmentation homomorphism $\mathbb{Z}[H] \to \mathbb{Z}$ sending each group element
to $1$. -/
noncomputable def augmentation (H : Type) [Group H] : MonoidAlgebra ℤ H →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ H (1 : H →* ℤ)).toRingHom

/-- A bundled $\mathbb{Z}[H]$-module for stating projective resolutions. -/
structure ZGModule (H : Type) [Group H] where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module (MonoidAlgebra ℤ H) carrier]

attribute [instance] ZGModule.addCommGroup ZGModule.module

/-- The trivial $\mathbb{Z}[H]$-module $\mathbb{Z}$, where $\mathbb{Z}[H]$ acts via the
augmentation homomorphism. -/
noncomputable def trivialZGModule (H : Type) [Group H] : ZGModule H where
  carrier := ℤ
  addCommGroup := inferInstance
  module := Module.compHom ℤ (augmentation H)

/-- A group $H$ is *finitely presented* if it is isomorphic to a group with finitely many
generators and finitely many relators. -/
def IsFinitelyPresented (H : Type) [Group H] : Prop :=
  ∃ (m : ℕ) (R : Finset (FreeGroup (Fin m))),
    Nonempty (H ≃* PresentedGroup (R : Set (FreeGroup (Fin m))))

/-- Type $\mathrm{FP}_n$ for a group $H$: the trivial $\mathbb{Z}[H]$-module $\mathbb{Z}$
admits a partial resolution of length $n$ by finitely generated projective
$\mathbb{Z}[H]$-modules. -/
def HasTypeFP (n : ℕ) (H : Type) [Group H] : Prop :=
  ∃ (P : Fin (n + 1) → ZGModule H),
    (∀ i, Module.Finite (MonoidAlgebra ℤ H) (P i).carrier) ∧
    (∀ i, Module.Projective (MonoidAlgebra ℤ H) (P i).carrier) ∧
    ∃ (ε : (P 0).carrier →ₗ[MonoidAlgebra ℤ H] (trivialZGModule H).carrier),
      Function.Surjective ε ∧
      ∃ (d : ∀ i : Fin n,
          (P i.succ).carrier →ₗ[MonoidAlgebra ℤ H] (P i.castSucc).carrier),
        (∀ h0 : 0 < n, LinearMap.range (d ⟨0, h0⟩) = LinearMap.ker ε) ∧
        (∀ (i : ℕ) (hi : i + 1 < n),
          LinearMap.range (d ⟨i + 1, hi⟩) =
            LinearMap.ker (d ⟨i, Nat.lt_of_succ_lt hi⟩))

/-- Finiteness property $F_n$ for a group $H$, via the Wall--Brown characterization:
type $F_0$ holds for every group, type $F_1$ is finite generation, and for $n \ge 2$,
type $F_n$ is equivalent to finite presentability together with type $\mathrm{FP}_n$. -/
def HasTypeF (n : ℕ) (H : Type) [Group H] : Prop :=
  match n with
  | 0 => True
  | 1 => Group.FG H
  | k + 2 => IsFinitelyPresented H ∧ HasTypeFP (k + 2) H

/-- Type $F_\infty$ for a group $H$: $H$ is of type $F_n$ for every $n \in \mathbb{N}$. -/
def HasTypeFInfty (H : Type) [Group H] : Prop :=
  ∀ n : ℕ, HasTypeF n H

/--
For $n \ge 3$, does every group of type $F_{n-1}$ embed as a subgroup of a group of
type $F_n$?
-/
@[category research open, AMS 20 55]
theorem kourovka_21_146 :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ (G : Type) [Group G], HasTypeF (n - 1) G →
        ∃ (H : Type) (_ : Group H), HasTypeF n H ∧
          ∃ φ : G →* H, Function.Injective φ := by
  sorry

/--
Stronger form of Problem 21.146: for $n \ge 3$, does every group of type $F_{n-1}$
embed as a subgroup of a group of type $F_\infty$?
-/
@[category research open, AMS 20 55]
theorem kourovka_21_146_finfty :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ (G : Type) [Group G], HasTypeF (n - 1) G →
        ∃ (H : Type) (_ : Group H), HasTypeFInfty H ∧
          ∃ φ : G →* H, Function.Injective φ := by
  sorry

end Kourovka.«21.146»
