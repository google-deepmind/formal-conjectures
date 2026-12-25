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
# Problem 21.128

by I. Soroko

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.128.
-/

@[expose] public section

namespace Kourovka.«21.128»

/-- Alternating word $a b a b \cdots$ of length $m$ on generators $a, b$ inside `FreeGroup B`. -/
def alternatingBraidWord {B : Type*} (a b : B) : ℕ → FreeGroup B
  | 0 => 1
  | m + 1 => FreeGroup.of a * alternatingBraidWord b a m

/--
Defining relators of the Artin group attached to a Coxeter matrix $M$: the braid relations
$\underbrace{s_i s_j s_i \cdots}_{m_{ij}} = \underbrace{s_j s_i s_j \cdots}_{m_{ij}}$.
-/
def artinRelators {B : Type*} (M : CoxeterMatrix B) : Set (FreeGroup B) :=
  {r | ∃ i j : B, 2 ≤ M i j ∧
    r = alternatingBraidWord i j (M i j) * (alternatingBraidWord j i (M i j))⁻¹}

/-- The Artin group $A(M)$ presented by the braid relations of the Coxeter matrix $M$. -/
abbrev ArtinGroup {B : Type*} (M : CoxeterMatrix B) : Type _ :=
  PresentedGroup (artinRelators M)

/-- The Artin group $A[F_4]$ of spherical type $F_4$. -/
abbrev ArtinF4 : Type := ArtinGroup CoxeterMatrix.F₄

/-- The Artin group $A[H_4]$ of spherical type $H_4$. -/
abbrev ArtinH4 : Type := ArtinGroup CoxeterMatrix.H₄

/--
Two groups $G_1$ and $G_2$ are *commensurable* if there exist finite-index subgroups
$H_1 \leqslant G_1$ and $H_2 \leqslant G_2$ with $H_1 \cong H_2$.
-/
def AreCommensurable (G₁ G₂ : Type*) [Group G₁] [Group G₂] : Prop :=
  ∃ (H₁ : Subgroup G₁) (H₂ : Subgroup G₂),
    H₁.FiniteIndex ∧ H₂.FiniteIndex ∧ Nonempty (H₁ ≃* H₂)

/--
Are the Artin groups $A[F_4]$ and $A[H_4]$ of spherical types $F_4$ and $H_4$ commensurable?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_128 : AreCommensurable ArtinF4 ArtinH4 := by
  sorry

/-- Commensurability of groups is reflexive. -/
@[category test, AMS 20]
theorem areCommensurable_refl (G : Type*) [Group G] : AreCommensurable G G :=
  ⟨⊤, ⊤, inferInstance, inferInstance, ⟨MulEquiv.subgroupCongr rfl⟩⟩

/-- Commensurability of groups is symmetric. -/
@[category test, AMS 20]
theorem AreCommensurable.symm {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h : AreCommensurable G₁ G₂) : AreCommensurable G₂ G₁ := by
  obtain ⟨H₁, H₂, h₁, h₂, ⟨e⟩⟩ := h
  exact ⟨H₂, H₁, h₂, h₁, ⟨e.symm⟩⟩

/-- The alternating braid word of length $3$ equals $aba$. -/
@[category test, AMS 20]
theorem alternatingBraidWord_three {B : Type*} (a b : B) :
    alternatingBraidWord a b 3 = FreeGroup.of a * FreeGroup.of b * FreeGroup.of a := by
  simp [alternatingBraidWord, mul_assoc]

end Kourovka.«21.128»
