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
# Problem 18.66

by N. Yu. Makarenko, E. I. Khukhro, P. Shumyatsky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.66.
-/

@[expose] public section

namespace Kourovka.«18.66»

/--
The subgroups $F$ and $H$ of $A$ generate a Frobenius group $FH$ with kernel $F$ and complement
$H$: both are nontrivial, $F$ is normal in $FH$, $F \cap H = 1$, and every nontrivial element of
$H$ acts fixed-point-freely by conjugation on $F$.
-/
def IsFrobeniusPair {A : Type*} [Group A] (F H : Subgroup A) : Prop :=
  F ≠ ⊥ ∧ H ≠ ⊥ ∧ F ⊓ H = ⊥ ∧ (F.subgroupOf (F ⊔ H)).Normal ∧
    ∀ h ∈ H, h ≠ 1 → ∀ f ∈ F, h * f * h⁻¹ = f → f = 1

/-- The subgroup $C_G(H)$ of elements of $G$ fixed by every automorphism in $H$. -/
def fixedSubgroup {G : Type*} [Group G] (H : Subgroup (MulAut G)) : Subgroup G where
  carrier := {g | ∀ φ ∈ H, φ g = g}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb φ hφ
    simp [ha φ hφ, hb φ hφ]
  inv_mem' := by
    intro a ha φ hφ
    simp [ha φ hφ]

/--
Suppose that a finite group $G$ admits a Frobenius group of automorphisms $FH$ with kernel $F$
and complement $H$ such that $GF$ is also a Frobenius group with kernel $G$ and complement $F$.
Is the derived length of $G$ bounded in terms of $|H|$ and the derived length of $C_G(H)$?

The condition on $GF$ means that every nontrivial element of $F$ acts fixed-point-freely on $G$.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_66 :
    ∀ a b : ℕ, ∃ c : ℕ, ∀ (G : Type) (_ : Group G), Finite G →
      ∀ F H : Subgroup (MulAut G), IsFrobeniusPair F H →
        (∀ φ ∈ F, φ ≠ 1 → ∀ g : G, φ g = g → g = 1) →
        Nat.card H = a → Group.derivedLength (fixedSubgroup H) = b →
          Group.IsSolvable G ∧ Group.derivedLength G ≤ c := by
  sorry

/-- Every element is fixed by the trivial group of automorphisms. -/
@[category test, AMS 20]
theorem fixedSubgroup_bot (G : Type*) [Group G] :
    fixedSubgroup (⊥ : Subgroup (MulAut G)) = ⊤ := by
  ext g
  simp [fixedSubgroup]

end Kourovka.«18.66»
