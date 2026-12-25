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
# Problem 21.129

by I. Soroko

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.129.
-/

@[expose] public section

namespace Kourovka.«21.129»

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

/--
An Artin group $A(M)$ is *of spherical type* if the associated Coxeter group $W(M)$ is finite.
-/
def IsSphericalType {B : Type*} (M : CoxeterMatrix B) : Prop :=
  Finite M.Group

/--
The word length of $g \in G$ with respect to a set $S$: the least length of a word in elements of
$S$ and their inverses representing $g$ (and $0$ if no such word exists).
-/
noncomputable def wordNorm {G : Type*} [Group G] (S : Set G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ l : List G, l.length = n ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧
    l.prod = g}

/--
Two groups $G_1$ and $G_2$ are *quasi-isometric* if they admit finite generating sets $S_1$, $S_2$
for which there is a map $f : G_1 \to G_2$ and constants $K \geqslant 1$, $C \geqslant 0$ such
that $f$ is a $(K, C)$-quasi-isometric embedding for the word metrics,
$$K^{-1} d_1(x, y) - C \leqslant d_2(f x, f y) \leqslant K\, d_1(x, y) + C,$$
and $f$ is $C$-quasi-surjective: every element of $G_2$ is at distance at most $C$ from the image.
-/
def AreQuasiIsometric (G₁ G₂ : Type*) [Group G₁] [Group G₂] : Prop :=
  ∃ S₁ : Set G₁, ∃ S₂ : Set G₂, S₁.Finite ∧ S₂.Finite ∧
    Subgroup.closure S₁ = ⊤ ∧ Subgroup.closure S₂ = ⊤ ∧
    ∃ f : G₁ → G₂, ∃ K C : ℝ, 1 ≤ K ∧ 0 ≤ C ∧
      (∀ x y : G₁,
        K⁻¹ * wordNorm S₁ (x⁻¹ * y) - C ≤ wordNorm S₂ ((f x)⁻¹ * f y) ∧
          (wordNorm S₂ ((f x)⁻¹ * f y) : ℝ) ≤ K * wordNorm S₁ (x⁻¹ * y) + C) ∧
      ∀ z : G₂, ∃ x : G₁, (wordNorm S₂ ((f x)⁻¹ * z) : ℝ) ≤ C

/--
Two groups $G_1$ and $G_2$ are *commensurable* if there exist finite-index subgroups
$H_1 \leqslant G_1$ and $H_2 \leqslant G_2$ with $H_1 \cong H_2$.
-/
def AreCommensurable (G₁ G₂ : Type*) [Group G₁] [Group G₂] : Prop :=
  ∃ (H₁ : Subgroup G₁) (H₂ : Subgroup G₂),
    H₁.FiniteIndex ∧ H₂.FiniteIndex ∧ Nonempty (H₁ ≃* H₂)

/--
If two Artin groups of spherical type are quasi-isometric, must they be commensurable?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_129 :
    ∀ (B₁ B₂ : Type) (_ : Finite B₁) (_ : Finite B₂) (M₁ : CoxeterMatrix B₁)
      (M₂ : CoxeterMatrix B₂),
      IsSphericalType M₁ → IsSphericalType M₂ →
        AreQuasiIsometric (ArtinGroup M₁) (ArtinGroup M₂) →
          AreCommensurable (ArtinGroup M₁) (ArtinGroup M₂) := by
  sorry

/-- Commensurability of groups is reflexive. -/
@[category test, AMS 20]
theorem areCommensurable_refl (G : Type*) [Group G] : AreCommensurable G G :=
  ⟨⊤, ⊤, inferInstance, inferInstance, ⟨MulEquiv.subgroupCongr rfl⟩⟩

/-- The identity map is a $(1, 0)$-quasi-isometry, so every finitely generated group is
quasi-isometric to itself. -/
@[category test, AMS 20]
theorem areQuasiIsometric_refl (G : Type*) [Group G] (S : Set G) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) : AreQuasiIsometric G G := by
  refine ⟨S, S, hS, hS, hgen, hgen, id, 1, 0, le_rfl, le_rfl, fun x y => ?_,
    fun z => ⟨z, ?_⟩⟩
  · simp only [id, inv_one, one_mul, sub_zero, add_zero]
    exact ⟨le_rfl, le_rfl⟩
  · have h1 : wordNorm S (1 : G) = 0 :=
      Nat.sInf_eq_zero.2 (Or.inl ⟨[], rfl, by simp, rfl⟩)
    simp [h1]

/-- The alternating braid word of length $3$ equals $aba$. -/
@[category test, AMS 20]
theorem alternatingBraidWord_three {B : Type*} (a b : B) :
    alternatingBraidWord a b 3 = FreeGroup.of a * FreeGroup.of b * FreeGroup.of a := by
  simp [alternatingBraidWord, mul_assoc]

end Kourovka.«21.129»
