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
# Optimal spectral matching for normal matrices

Q. Tang, *A Truncated Singular-Value Bound for Spectral Variation of Normal Matrices*,
[§§1–3](https://arxiv.org/html/2609.09177v2). Questions 1, 2 and 4 in §3 concern
the sharp perturbation constants for normal matrices.
-/

@[expose] public section

namespace Arxiv.«2609.09177»

open Finset
open scoped Matrix.Norms.L2Operator

local notation "Mat" n:arg => Matrix (Fin n) (Fin n) ℂ

/-- The smallest maximum distance between paired entries, over all permutations. -/
noncomputable def matchingDistance {n : ℕ} (a b : Fin n → ℂ) : ℝ :=
  univ.inf' univ_nonempty fun σ : Equiv.Perm (Fin n) ↦ ‖a - b ∘ σ‖

@[category API, AMS 15]
theorem matchingDistance_le_iff {n : ℕ} [NeZero n] {a b : Fin n → ℂ} {r : ℝ} :
    matchingDistance a b ≤ r ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, ‖a i - b (σ i)‖ ≤ r := by
  simp [matchingDistance, inf'_le_iff, pi_norm_le_iff_of_nonempty]

/-- Tang's Hall duality (Lemma 2.1), in threshold form. A matching of radius $r$ exists
exactly when every index rectangle with $|I|+|J|=n+1$ contains a pair within distance $r$. -/
@[category API, AMS 5 15]
theorem matchingDistance_le_iff_rectangles {n : ℕ} [NeZero n] {a b : Fin n → ℂ} {r : ℝ} :
    matchingDistance a b ≤ r ↔
      ∀ I J : Finset (Fin n), #I + #J = n + 1 → ∃ i ∈ I, ∃ j ∈ J, ‖a i - b j‖ ≤ r := by
  classical
  rw [matchingDistance_le_iff]
  constructor
  · rintro ⟨σ, hσ⟩ I J hIJ
    have hsize : #(univ : Finset (Fin n)) < #(I.image σ) + #J := by
      rw [card_univ, Fintype.card_fin, card_image_of_injective _ σ.injective, hIJ]
      omega
    obtain ⟨j, hj⟩ := inter_nonempty_of_card_lt_card_add_card
      (subset_univ _) (subset_univ _) hsize
    obtain ⟨himg, hJ⟩ := mem_inter.mp hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp himg
    exact ⟨i, hi, _, hJ, hσ i⟩
  · intro h
    let adj (i : Fin n) := univ.filter (fun j ↦ ‖a i - b j‖ ≤ r)
    suffices hall : ∀ I : Finset (Fin n), #I ≤ #(I.biUnion adj) by
      obtain ⟨f, hf, hfadj⟩ := (all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
      exact ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩,
        fun i ↦ (mem_filter.mp (hfadj i)).2⟩
    intro I
    by_contra! hI
    have hIn : #I ≤ n := by simpa using I.card_le_univ
    have hc : n + 1 - #I ≤ #((I.biUnion adj)ᶜ) := by
      rw [card_compl, Fintype.card_fin]
      omega
    obtain ⟨J, hJ, hcard⟩ := exists_subset_card_eq hc
    obtain ⟨i, hi, j, hj, hij⟩ := h I J (by omega)
    exact (mem_compl.mp (hJ hj)) (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hij⟩⟩)

/-- Relabeling either eigenvalue list preserves its optimal matching distance. -/
@[category API, AMS 15]
theorem matchingDistance_reindex {n : ℕ} [NeZero n] (a b : Fin n → ℂ)
    (u v : Equiv.Perm (Fin n)) : matchingDistance (a ∘ u) (b ∘ v) = matchingDistance a b := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := matchingDistance_le_iff.mp (le_refl (matchingDistance a b))
    exact matchingDistance_le_iff.mpr ⟨u.trans (σ.trans v.symm), fun i ↦ by simpa using hσ (u i)⟩
  · obtain ⟨σ, hσ⟩ := matchingDistance_le_iff.mp (le_refl (matchingDistance (a ∘ u) (b ∘ v)))
    exact matchingDistance_le_iff.mpr ⟨u.symm.trans (σ.trans v), fun i ↦ by
      simpa using hσ (u.symm i)⟩

/-- An enumeration of all eigenvalues of $A$, with their algebraic multiplicities. -/
def ListsSpectrum {n : ℕ} (A : Mat n) (a : Fin n → ℂ) : Prop :=
  (List.ofFn a : Multiset ℂ) = A.charpoly.roots

@[category API, AMS 15]
theorem ListsSpectrum.reindex {n : ℕ} {A : Mat n} {a : Fin n → ℂ} (ha : ListsSpectrum A a)
    (σ : Equiv.Perm (Fin n)) : ListsSpectrum A (a ∘ σ) :=
  (Multiset.coe_eq_coe.mpr (σ.ofFn_comp_perm a)).trans ha

@[category API, AMS 15]
theorem exists_listsSpectrum {n : ℕ} (A : Mat n) : ∃ a, ListsSpectrum A a := by
  have enum (l : List ℂ) {m : ℕ} (h : l.length = m) : ∃ a : Fin m → ℂ, List.ofFn a = l := by
    subst m
    exact ⟨l.get, l.ofFn_get⟩
  have hlen : A.charpoly.roots.toList.length = n := by
    rw [Multiset.length_toList, ← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots]
    simp
  obtain ⟨a, ha⟩ := enum _ hlen
  exact ⟨a, by simp [ListsSpectrum, ha]⟩

@[category API, AMS 15]
theorem listsSpectrum_diagonal {n : ℕ} (a : Fin n → ℂ) : ListsSpectrum (Matrix.diagonal a) a := by
  unfold ListsSpectrum
  rw [Matrix.charpoly_diagonal, ← Fin.univ_val_map]
  simpa only [Finset.prod, Multiset.map_map, Function.comp_def] using
    (Polynomial.roots_multiset_prod_X_sub_C (univ.val.map a)).symm

/-- Diagonal matrices satisfy the perturbation inequality with constant one. -/
@[category API, AMS 15]
theorem matchingDistance_diagonal_le {n : ℕ} [NeZero n] (a b : Fin n → ℂ) :
    matchingDistance a b ≤ ‖Matrix.diagonal a - Matrix.diagonal b‖ := by
  rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal, matchingDistance_le_iff]
  exact ⟨Equiv.refl _, fun i ↦ norm_le_pi_norm (a - b) i⟩

@[category API, AMS 15]
theorem matchingDistance_const {n : ℕ} [NeZero n] (z w : ℂ) :
    matchingDistance (fun _ : Fin n ↦ z) (fun _ ↦ w) = ‖z - w‖ := by
  simp [matchingDistance, Function.comp_def, Pi.sub_def]

/-- Ratios of optimal spectral matching distance to the operator norm of the difference,
over distinct pairs of normal complex matrices of order $n$. -/
def spectralRatios (n : ℕ) : Set ℝ :=
  {r | ∃ (A B : Mat n) (a b : Fin n → ℂ), IsStarNormal A ∧ IsStarNormal B ∧ A ≠ B ∧
    ListsSpectrum A a ∧ ListsSpectrum B b ∧ matchingDistance a b / ‖A - B‖ = r}

/-- The zero and identity matrices attain ratio one in every positive dimension. -/
@[category API, AMS 15]
theorem one_mem_spectralRatios (n : ℕ) [NeZero n] : 1 ∈ spectralRatios n := by
  refine ⟨0, 1, fun _ ↦ 0, fun _ ↦ 1, inferInstance, inferInstance, zero_ne_one, ?_, ?_, ?_⟩
  · simpa using listsSpectrum_diagonal (fun _ : Fin n ↦ 0)
  · simpa only [Matrix.diagonal_one] using listsSpectrum_diagonal (fun _ : Fin n ↦ 1)
  · simp [matchingDistance_const]

noncomputable def sharp_spectral_variation.answer : ℝ := by sorry

/-- Tang, §3, question 1. Determine the sharp universal spectral variation constant $c_*$,
the supremum of the matching ratios over normal matrices of every positive order. -/
@[category research open, question value, AMS 15]
theorem sharp_spectral_variation :
    IsLUB (⋃ n : ℕ, spectralRatios (n + 1)) sharp_spectral_variation.answer := by
  sorry

noncomputable def sharp_spectral_variation.variants.order_three.answer : ℝ := by sorry

/-- Tang, §3, question 2. Determine the sharp spectral variation constant $c_3$ for
$3\times 3$ normal complex matrices. -/
@[category research open, question value, AMS 15]
theorem sharp_spectral_variation.variants.order_three :
    IsLUB (spectralRatios 3) order_three.answer := by
  sorry

/-- Krause's example and Tang's Theorem 1.1 bound $c_3$ between $\sqrt{28/27}$ and $\sqrt{2}$. -/
@[category research solved, AMS 15]
theorem sharp_spectral_variation.variants.order_three_bounds :
    Real.sqrt (28 / 27) ≤ sSup (spectralRatios 3) ∧ sSup (spectralRatios 3) ≤ Real.sqrt 2 := by
  sorry

noncomputable def sharp_spectral_variation.variants.higher_order.answer (n : ℕ) : ℝ := by sorry

/-- Tang, §3, question 4. Determine the sharp spectral variation constant $c_n$ for
each matrix order $n\ge 4$. -/
@[category research open, question value, AMS 15]
theorem sharp_spectral_variation.variants.higher_order (n : ℕ) (hn : 4 ≤ n) :
    IsLUB (spectralRatios n) (higher_order.answer n) := by
  sorry

/-- Tang, §3, question 4. Is the operator-norm bound (3) sharp in any dimension $n\ge 3$? -/
@[category research open, question, AMS 15]
theorem sharp_spectral_variation.variants.operator_norm_sharp :
    ∃ n ≥ 3, IsLUB (spectralRatios n) (Real.sqrt (((n + 1) / 2 : ℕ) : ℝ)) := by
  sorry

end Arxiv.«2609.09177»
