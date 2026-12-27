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
# Quasi-isometry of Thompson's group $F$ with $F\times\mathbb{Z}$ and $F\times F$

Kourovka Notebook Problem 21.145 asks whether Thompson's group $F$ is quasi-isometric to
$F\times\mathbb{Z}$ and whether it is quasi-isometric to $F\times F$.

Thompson's group $F$ is the group with presentation
$\langle x_0,x_1\mid [x_0 x_1^{-1},x_0^{-1}x_1 x_0]=[x_0 x_1^{-1},x_0^{-2}x_1 x_0^2]=1\rangle$.
The word metric of a finitely generated group is the path metric of a Cayley graph for a finite
generating family. Two finitely generated groups are quasi-isometric if some map between them
changes word distances by at most a linear factor and an additive constant, and has coarsely
dense image. Burillo showed that $F\times\mathbb{Z}$ quasi-isometrically embeds in $F$, and
Kodama showed that $F$ quasi-retracts onto $F\times F$. Neither result decides whether the
groups themselves are quasi-isometric. The December 2026 Kourovka Notebook lists Problem 21.145
with no solution comment.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 21.145.
- J. Burillo, *Quasi-isometrically embedded subgroups of Thompson's group $F$*, J. Algebra
  **212** (1999), 65--78.
- Y. Kodama, *Quasi-retracts of Thompson's groups $F$ and $T$*, arXiv:2612.18263, 2026.
-/

@[expose] public section

namespace ThompsonQuasiIsometry

/-- The two standard relators in the finite presentation of Thompson's group $F$. -/
def thompsonFRelations : Set (FreeGroup (Fin 2)) :=
  let x0 : FreeGroup (Fin 2) := FreeGroup.of 0
  let x1 : FreeGroup (Fin 2) := FreeGroup.of 1
  let comm := fun u v : FreeGroup (Fin 2) => u * v * u⁻¹ * v⁻¹
  {comm (x0 * x1⁻¹) (x0⁻¹ * x1 * x0),
    comm (x0 * x1⁻¹) ((x0 ^ 2)⁻¹ * x1 * x0 ^ 2)}

/-- Thompson's group $F$, defined by its standard finite presentation on two generators. -/
abbrev ThompsonF :=
  PresentedGroup thompsonFRelations

/-- Thompson's group $F$ is finitely generated. -/
instance : Group.FG ThompsonF :=
  Group.fg_iff.mpr
    ⟨Set.range (PresentedGroup.of : Fin 2 → ThompsonF),
      PresentedGroup.closure_range_of thompsonFRelations, Set.finite_range _⟩

/-- The word distance of two group elements with respect to a generating family. -/
noncomputable def wordDist {G ι : Type*} [Group G] (P : Group.Generators G ι) (g h : G) : ℕ :=
  P.wordLength (g⁻¹ * h)

/-- A map of groups is a quasi-isometry for the given generating families if it distorts word
distances by at most a linear factor and an additive constant, and its image is coarsely dense. -/
def IsQuasiIsometry {G H ι κ : Type*} [Group G] [Group H]
    (PG : Group.Generators G ι) (PH : Group.Generators H κ) (f : G → H) : Prop :=
  ∃ K C R : ℝ, 1 ≤ K ∧ 0 ≤ C ∧ 0 ≤ R ∧
    (∀ g₁ g₂ : G,
      (1 / K) * wordDist PG g₁ g₂ - C ≤ wordDist PH (f g₁) (f g₂) ∧
        wordDist PH (f g₁) (f g₂) ≤ K * wordDist PG g₁ g₂ + C) ∧
      ∀ h : H, ∃ g : G, wordDist PH (f g) h ≤ R

/-- Two groups are quasi-isometric if some finite generating families admit a quasi-isometry. -/
def QuasiIsometric (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ (n m : ℕ) (PG : Group.Generators G (Fin n)) (PH : Group.Generators H (Fin m))
    (f : G → H), IsQuasiIsometry PG PH f

/-- The identity element has word length zero. -/
@[category test, AMS 20]
theorem wordLength_one {G ι : Type*} [Group G] (P : Group.Generators G ι) :
    P.wordLength (1 : G) = 0 :=
  Group.Generators.wordLength_one P

/-- The word distance from an element to itself is zero. -/
@[category test, AMS 20]
theorem wordDist_self {G ι : Type*} [Group G] (P : Group.Generators G ι) (g : G) :
    wordDist P g g = 0 := by
  simp [wordDist]

/-- The identity map is a quasi-isometry of a group to itself. -/
@[category test, AMS 20]
theorem isQuasiIsometry_id {G ι : Type*} [Group G] (P : Group.Generators G ι) :
    IsQuasiIsometry P P id := by
  refine ⟨1, 0, 0, le_rfl, le_rfl, le_rfl, ?_, ?_⟩
  · intro g₁ g₂
    simp [wordDist]
  · intro h
    exact ⟨h, by simp [wordDist]⟩

/-- Every finitely generated group is quasi-isometric to itself. -/
@[category test, AMS 20]
theorem quasiIsometric_refl (G : Type*) [Group G] [Group.FG G] : QuasiIsometric G G := by
  obtain ⟨n, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ‹Group.FG G›
  exact ⟨n, n, P, P, id, isQuasiIsometry_id P⟩

/-- The products $F\times\mathbb{Z}$ and $F\times F$ are finitely generated. -/
@[category test, AMS 20]
theorem fg_thompsonF_products :
    Group.FG (ThompsonF × Multiplicative ℤ) ∧ Group.FG (ThompsonF × ThompsonF) :=
  ⟨inferInstance, inferInstance⟩

/-- **Kourovka Notebook Problem 21.145(a).** Is Thompson's group $F$ quasi-isometric to
$F\times\mathbb{Z}$? -/
@[category research open, question, AMS 20]
theorem kourovka_21_145_a :
    QuasiIsometric ThompsonF (ThompsonF × Multiplicative ℤ) := by
  sorry

/-- **Kourovka Notebook Problem 21.145(b).** Is Thompson's group $F$ quasi-isometric to
$F\times F$? -/
@[category research open, question, AMS 20]
theorem kourovka_21_145_b :
    QuasiIsometric ThompsonF (ThompsonF × ThompsonF) := by
  sorry

end ThompsonQuasiIsometry
