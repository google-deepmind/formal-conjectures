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
# Conjecture 21.119

by E. Schesler

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.119.
-/

@[expose] public section

namespace Kourovka.«21.119»

/-- The augmentation homomorphism $\mathbb{Z}[H] \to \mathbb{Z}$ sending each group element
to $1$. -/
noncomputable def augmentation (H : Type) [Group H] : MonoidAlgebra ℤ H →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ H (1 : H →* ℤ)).toRingHom

/-- Bundled $\mathbb{Z}[H]$-module for concise statement of projective resolutions. -/
structure ZGModule (H : Type) [Group H] where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module (MonoidAlgebra ℤ H) carrier]

attribute [instance] ZGModule.addCommGroup ZGModule.module

/-- The trivial $\mathbb{Z}[H]$-module $\mathbb{Z}$, on which $\mathbb{Z}[H]$ acts through
the augmentation homomorphism. -/
noncomputable def trivialZGModule (H : Type) [Group H] : ZGModule H where
  carrier := ℤ
  addCommGroup := inferInstance
  module := Module.compHom ℤ (augmentation H)

/-- A group is *finitely presented* if it admits a presentation with finitely many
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

/-- Finiteness property $F_n$ for a group $H$, via the Wall–Brown characterization:
type $F_0$ holds for every group, type $F_1$ is finite generation, and for $n \ge 2$,
type $F_n$ is equivalent to finite presentability together with type $\mathrm{FP}_n$. -/
def HasTypeF (n : ℕ) (H : Type) [Group H] : Prop :=
  match n with
  | 0 => True
  | 1 => Group.FG H
  | k + 2 => IsFinitelyPresented H ∧ HasTypeFP (k + 2) H

/--
Does there exist a group $G$ that contains a family $(G_n)_{n \in \mathbb{N}}$ of
finite-index subgroups such that for every $n$ there is a homomorphism
$f_n : G_n \to \mathbb{Z}$ whose kernel is of type $F_n$, but not of type $F_{n+1}$?
-/
@[category research open, AMS 20]
theorem kourovka_21_119 :
    ∃ (G : Type) (_ : Group G) (H : ℕ → Subgroup G),
      (∀ n, (H n).FiniteIndex) ∧
      ∀ n, ∃ f : H n →* Multiplicative ℤ,
        HasTypeF n f.ker ∧ ¬ HasTypeF (n + 1) f.ker := by
  sorry

end Kourovka.«21.119»
