/-
Copyright 2025 The Formal Conjectures Authors.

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
# Determinantal conjecture

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Determinantal_conjecture)
- M. Marcus, *Derivations, Plücker relations, and the numerical range*,
  Indiana Univ. Math. J. **22** (1973), 1137–1149.
- G. N. de Oliveira, *Research problem: Normal matrices*, Linear and Multilinear Algebra
  **12** (1982), 153–154.
-/

@[expose] public section

/- Formalisation note: Here, we represent the two normal matrices as $U_1 D_1 U_1^*$ and
$U_2 D_2 U_2^*$ respectively, where $U_1, U_2$ are unitary and $D_1, D_2$
are diagonal. This is an universal form of a normal matrix,
allowing to retrieve $\lambda (A)_i$ as ${D_1}_{i,i}$, whereas the current mathlib
doesn't support obtaining the vector of eigenvalues from a general normal
non-Hermitian matrix. -/

open Matrix

namespace DeterminantalConjecture

/--
Does the determinant of the sum $A + B$ of two $n \times n$ normal
complex matrices $A$ and $B$ always lie in the convex hull
of the $n!$ points $\prod\_i (\lambda(A)\_i + \lambda(B)\_{\sigma(i)})$?
Here the numbers $\lambda(A)\_i$ and $\lambda(B)\_i$ are
the eigenvalues of $A$ and $B$, and $\sigma$ is an element of the symmetric
group $S\_n$.
-/
@[category research open, AMS 15]
theorem determinantal_conjecture
    (n : Type) [Fintype n] [DecidableEq n]
    (d1 d2 : n → ℂ) (U1 U2 : unitary (Matrix n n ℂ)) :
    (U1 * Matrix.diagonal d1 * star U1 + U2 * Matrix.diagonal d2 * star U2).det
      ∈ convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n } := by
  sorry

/-- The permutation products $\prod_i(a_i+b_{\sigma(i)})$. -/
def permutationProducts {n : ℕ} (a b : Fin n → ℂ) : Set ℂ :=
  {z | ∃ σ : Equiv.Perm (Fin n), z = ∏ i, (a i + b (σ i))}

@[category API, AMS 15]
lemma perm_unitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℂ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix]
  rw [show σ.permMatrix ℂ * (σ⁻¹).permMatrix ℂ = ((σ⁻¹) * σ).permMatrix ℂ from
    (Matrix.permMatrix_mul (σ⁻¹) σ).symm]
  simp

@[category API, AMS 15]
lemma perm_conj_diag {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Fin n → ℂ) :
    σ.permMatrix ℂ * diagonal b * star (σ.permMatrix ℂ) =
      diagonal (fun i => b (σ i)) := by
  rw [star_eq_conjTranspose, conjTranspose_permMatrix]
  have h1 : σ.permMatrix ℂ * diagonal b = (diagonal b).submatrix σ id :=
    PEquiv.toMatrix_toPEquiv_mul σ (diagonal b)
  rw [h1, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp only [submatrix_apply, diagonal_apply, id_eq, Equiv.Perm.inv_def, Equiv.symm_symm]
  by_cases h : i = j
  · subst h; simp
  · have : σ i ≠ σ j := fun hij => h (σ.injective hij)
    simp [h, this]

/-- The conjecture holds for $n=0$: both sides equal $1$. -/
@[category test, AMS 15]
theorem determinantal_conjecture.variants.fin_zero (a b : Fin 0 → ℂ)
    (U : Matrix.unitaryGroup (Fin 0) ℂ) :
    (diagonal a + (U : Matrix (Fin 0) (Fin 0) ℂ) * diagonal b *
        star (U : Matrix (Fin 0) (Fin 0) ℂ)).det ∈
      convexHull ℝ (permutationProducts a b) := by
  have hdet : (diagonal a + (U : Matrix (Fin 0) (Fin 0) ℂ) * diagonal b *
      star (U : Matrix (Fin 0) (Fin 0) ℂ)).det = 1 := det_isEmpty
  have hprod : (1 : ℂ) ∈ permutationProducts a b := ⟨1, by simp⟩
  rw [hdet]
  exact subset_convexHull ℝ _ hprod

/-- The conjecture holds for $n=1$: the determinant equals $a_0+b_0$. -/
@[category test, AMS 15]
theorem determinantal_conjecture.variants.fin_one (a b : Fin 1 → ℂ)
    (U : Matrix.unitaryGroup (Fin 1) ℂ) :
    (diagonal a + (U : Matrix (Fin 1) (Fin 1) ℂ) * diagonal b *
        star (U : Matrix (Fin 1) (Fin 1) ℂ)).det ∈
      convexHull ℝ (permutationProducts a b) := by
  let M : Matrix (Fin 1) (Fin 1) ℂ := U
  have hU : M * star M = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hmod : M 0 0 * starRingEnd ℂ (M 0 0) = 1 := by
    have := congrArg (fun N : Matrix (Fin 1) (Fin 1) ℂ => N 0 0) hU
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.star_def] at this
    exact this
  have hentry : (M * diagonal b * star M) 0 0 = b 0 * (M 0 0 * starRingEnd ℂ (M 0 0)) := by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_one,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def]
    simp
    ring
  have hdet : (diagonal a + M * diagonal b * star M).det = a 0 + b 0 := by
    rw [det_fin_one]
    simp only [Matrix.add_apply, Matrix.diagonal_apply, hentry]
    simp
    linear_combination (b 0) * hmod
  have hprod : a 0 + b 0 ∈ permutationProducts a b := ⟨1, by simp⟩
  change (diagonal a + M * diagonal b * star M).det ∈ convexHull ℝ (permutationProducts a b)
  rw [hdet]
  exact subset_convexHull ℝ _ hprod

/-- If $U=1$, the determinant equals the identity permutation product. -/
@[category test, AMS 15]
theorem determinantal_conjecture.variants.one_matrix {n : ℕ} (a b : Fin n → ℂ) :
    (diagonal a + ((1 : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * diagonal b *
        star ((1 : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)).det ∈
      convexHull ℝ (permutationProducts a b) := by
  have hdet :
      (diagonal a + ((1 : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * diagonal b *
        star ((1 : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)).det =
      ∏ i, (a i + b i) := by
    simp [star_one, diagonal_add, det_diagonal]
  have hprod : (∏ i, (a i + b i)) ∈ permutationProducts a b := ⟨1, by simp⟩
  rw [hdet]
  exact subset_convexHull ℝ _ hprod

/-- If $U$ is a permutation matrix, the determinant equals the corresponding permutation
product. -/
@[category test, AMS 15]
theorem determinantal_conjecture.variants.permMatrix {n : ℕ} (a b : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) :
    (diagonal a + σ.permMatrix ℂ * diagonal b * star (σ.permMatrix ℂ)).det ∈
      convexHull ℝ (permutationProducts a b) := by
  have hdet :
      (diagonal a + σ.permMatrix ℂ * diagonal b * star (σ.permMatrix ℂ)).det =
      ∏ i, (a i + b (σ i)) := by
    rw [perm_conj_diag, diagonal_add, det_diagonal]
  have hprod : (∏ i, (a i + b (σ i))) ∈ permutationProducts a b := ⟨σ, rfl⟩
  rw [hdet]
  exact subset_convexHull ℝ _ hprod

/-- The conjecture holds for $n=2$. This case is solved; see Marcus (1973). -/
@[category research solved, AMS 15]
theorem determinantal_conjecture.variants.fin_two (a b : Fin 2 → ℂ)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (diagonal a + (U : Matrix (Fin 2) (Fin 2) ℂ) * diagonal b *
        star (U : Matrix (Fin 2) (Fin 2) ℂ)).det ∈
      convexHull ℝ (permutationProducts a b) := by
  sorry



end DeterminantalConjecture
