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
# Faithful transitive amenable actions of a Hilbert modular group

Kourovka Notebook Problem 20.24 asks whether the group $SL_2(\mathbb{Z}[\sqrt{2}])$ admits a
faithful transitive amenable action.

The group $SL_2(\mathbb{Z}[\sqrt{2}])$ is the group of $2\times 2$ matrices of determinant $1$
with entries in the ring $\mathbb{Z}[\sqrt{2}]$. An action of a group $G$ on a set $X$ is
amenable if $X$ admits a $G$-invariant mean: a finitely additive probability measure on all
subsets of $X$ that is unchanged by the action of $G$. The action is faithful if only the
identity fixes every point, and transitive if every point can be moved to every other point.
The December 2026 Kourovka Notebook lists Problem 20.24 with no solution comment.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 20.24.
- Y. Glasner and N. Monod, *Amenable actions, free products and a fixed point property*,
  Bull. London Math. Soc. **39** (2007), 138--150.
-/

@[expose] public section

open scoped Pointwise

namespace HilbertModularAmenableAction

/-- The Hilbert modular group $SL_2(\mathbb{Z}[\sqrt{2}])$. -/
abbrev HilbertModularGroup :=
  Matrix.SpecialLinearGroup (Fin 2) (Zsqrtd 2)

/-- A mean on `X` is a finitely additive probability set function defined on every subset. -/
def IsMean {X : Type*} (μ : Set X → ℝ) : Prop :=
  μ Set.univ = 1 ∧ (∀ A, 0 ≤ μ A) ∧
    ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B

/-- A mean on a `G`-set is invariant if it is unchanged by the action of every group element. -/
def IsInvariantMean {G X : Type*} [Group G] [MulAction G X] (μ : Set X → ℝ) : Prop :=
  IsMean μ ∧ ∀ (g : G) (A : Set X), μ (g • A) = μ A

/-- An action is amenable if the underlying set admits an invariant mean. -/
def IsAmenableAction (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∃ μ : Set X → ℝ, IsInvariantMean (G := G) μ

/-- An action is faithful if only the identity fixes every point. -/
def IsFaithfulAction (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ g : G, (∀ x : X, g • x = x) → g = 1

/-- An action is transitive if every point can be moved to every other point. -/
def IsTransitiveAction (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ x y : X, ∃ g : G, g • x = y

/-- Every matrix in $SL_2(\mathbb{Z}[\sqrt{2}])$ has determinant $1$. -/
@[category test, AMS 20]
theorem det_eq_one (A : HilbertModularGroup) : (A : Matrix (Fin 2) (Fin 2) (Zsqrtd 2)).det = 1 :=
  A.2

/-- The square of $\sqrt{2}$ in $\mathbb{Z}[\sqrt{2}]$ is $2$. -/
@[category test, AMS 20]
theorem sqrtd_mul_self : (Zsqrtd.sqrtd : Zsqrtd 2) * Zsqrtd.sqrtd = 2 := by
  ext <;> simp

/-- Left multiplication of a group on itself is a faithful action. -/
@[category test, AMS 20]
theorem isFaithfulAction_left (G : Type*) [Group G] : IsFaithfulAction G G := by
  intro g hg
  simpa using hg 1

/-- Left multiplication of a group on itself is a transitive action. -/
@[category test, AMS 20]
theorem isTransitiveAction_left (G : Type*) [Group G] : IsTransitiveAction G G := by
  intro x y
  exact ⟨y * x⁻¹, by simp⟩

/-- The action of any group on a singleton is amenable. -/
@[category test, AMS 20]
theorem isAmenableAction_punit (G : Type*) [Group G] : IsAmenableAction G PUnit := by
  classical
  refine ⟨fun A => if A.Nonempty then 1 else 0, ?_, ?_⟩
  · refine ⟨by simp, fun A => ?_, ?_⟩
    · by_cases hA : A.Nonempty <;> simp [hA]
    intro A B hAB
    by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
    · obtain ⟨a, ha⟩ := hA
      obtain ⟨b, hb⟩ := hB
      have : a = b := Subsingleton.elim _ _
      exact (hAB.le_bot ⟨ha, this ▸ hb⟩).elim
    · have hU : (A ∪ B).Nonempty := hA.mono Set.subset_union_left
      simp [hA, hB, hU]
    · have hU : (A ∪ B).Nonempty := hB.mono Set.subset_union_right
      simp [hA, hB, hU]
    · have hU : ¬ (A ∪ B).Nonempty := by
        rintro ⟨x, hx⟩
        exact hx.elim (fun h => hA ⟨x, h⟩) (fun h => hB ⟨x, h⟩)
      simp [hA, hB, hU]
  · intro g A
    have hsmul : g • A = A := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [Subsingleton.elim (g • y) y] using hy
      · intro hx
        exact ⟨x, hx, Subsingleton.elim _ _⟩
    simp [hsmul]

/-- **Kourovka Notebook Problem 20.24.** Does $SL_2(\mathbb{Z}[\sqrt{2}])$ admit a faithful
transitive amenable action? -/
@[category research open, question, AMS 20]
theorem kourovka_20_24 :
    ∃ (X : Type) (_ : MulAction HilbertModularGroup X),
      IsFaithfulAction HilbertModularGroup X ∧
        IsTransitiveAction HilbertModularGroup X ∧
          IsAmenableAction HilbertModularGroup X := by
  sorry

end HilbertModularAmenableAction
