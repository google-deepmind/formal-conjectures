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
# Conjecture 14.12

by V. G. Bardakov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.12.
-/

@[expose] public section

namespace Kourovka.«14.12»

/-- The relators of the braid group $B_n$ on the generators $\sigma_0,\dots,\sigma_{n-2}$:
$\sigma_i\sigma_j=\sigma_j\sigma_i$ for $j\geqslant i+2$, and
$\sigma_i\sigma_{i+1}\sigma_i=\sigma_{i+1}\sigma_i\sigma_{i+1}$. -/
def braidRelators (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | ∃ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j ∧
      r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹} ∪
    {r | ∃ i j : Fin (n - 1), (i : ℕ) + 1 = j ∧
      r = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹}

/-- The braid group $B_n$ on $n$ strands. -/
abbrev BraidGroup (n : ℕ) : Type := PresentedGroup (braidRelators n)

/-- A group $G$ is conjugacy separable if any two non-conjugate elements of $G$ have non-conjugate
images in some finite quotient of $G$. -/
def IsConjugacySeparable (G : Type*) [Group G] : Prop :=
  ∀ a b : G, ¬ IsConj a b → ∃ (N : Subgroup G) (_ : N.Normal), N.FiniteIndex ∧
    ¬ IsConj (a : G ⧸ N) (b : G ⧸ N)

/--
(Yu. I. Merzlyakov, J. S. Birman). Is it true that all braid groups $B_{n}$, $n\geqslant 3$, are
conjugacy separable?
-/
@[category research open, question, AMS 20]
theorem kourovka_14_12 :
    ∀ n : ℕ, 3 ≤ n → IsConjugacySeparable (BraidGroup n) := by
  sorry

/-- The braid relation $\sigma_i\sigma_{i+1}\sigma_i=\sigma_{i+1}\sigma_i\sigma_{i+1}$ holds in
$B_n$. -/
@[category test, AMS 20]
theorem braid_relation {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    (PresentedGroup.of i * PresentedGroup.of j * PresentedGroup.of i : BraidGroup n) =
      PresentedGroup.of j * PresentedGroup.of i * PresentedGroup.of j :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr ⟨i, j, h, rfl⟩)

/-- Every finite group is conjugacy separable. -/
@[category test, AMS 20]
theorem isConjugacySeparable_of_finite (G : Type*) [Group G] [Finite G] :
    IsConjugacySeparable G := fun _ _ h ↦
  ⟨⊥, inferInstance, inferInstance, fun hN ↦
    h ((QuotientGroup.quotientBot (G := G)).toMonoidHom.map_isConj hN)⟩

/-- Every conjugacy separable group is residually finite. -/
@[category test, AMS 20]
theorem IsConjugacySeparable.residuallyFinite {G : Type*} [Group G] (h : IsConjugacySeparable G) :
    Group.ResiduallyFinite G := by
  rw [Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup]
  intro g hg
  obtain ⟨N, hN, hfin, hconj⟩ := h g 1 (by simpa [isConj_one_left] using hg)
  exact ⟨⟨N, hN, hfin⟩, fun hgN ↦ hconj (by simp [(QuotientGroup.eq_one_iff g).2 hgN])⟩

end Kourovka.«14.12»
