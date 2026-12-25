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
lemma mul_diag_star_apply (b : Fin 2 → ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (U * diagonal b * star U) i j =
      U i 0 * b 0 * starRingEnd ℂ (U j 0) + U i 1 * b 1 * starRingEnd ℂ (U j 1) := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Complex.star_def]
  fin_cases i <;> fin_cases j <;> simp

@[category API, AMS 15]
lemma row_unitary (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U * star U = 1) (i j : Fin 2) :
    U i 0 * starRingEnd ℂ (U j 0) + U i 1 * starRingEnd ℂ (U j 1) = if i = j then 1 else 0 := by
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) hU
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def] at this
  exact this

@[category API, AMS 15]
lemma col_unitary (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : star U * U = 1) (i j : Fin 2) :
    starRingEnd ℂ (U 0 i) * U 0 j + starRingEnd ℂ (U 1 i) * U 1 j = if i = j then 1 else 0 := by
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) hU
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def] at this
  exact this

/-- For $n=2$, the determinant is the convex combination of the two permutation products with
weights $|U_{00}|^2$ and $|U_{01}|^2$. -/
@[category API, AMS 15]
lemma det_two (a b : Fin 2 → ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U * star U = 1) :
    (diagonal a + U * diagonal b * star U).det =
      (U 0 0 * starRingEnd ℂ (U 0 0)) * ((a 0 + b 0) * (a 1 + b 1)) +
      (U 0 1 * starRingEnd ℂ (U 0 1)) * ((a 0 + b 1) * (a 1 + b 0)) := by
  have hU' : star U * U = 1 := mul_eq_one_comm.mp hU
  have r00 := row_unitary U hU 0 0; simp at r00
  have r01 := row_unitary U hU 0 1; simp at r01
  have r10 := row_unitary U hU 1 0; simp at r10
  have c00 := col_unitary U hU' 0 0; simp at c00
  have hp : U 0 0 * starRingEnd ℂ (U 0 0) = starRingEnd ℂ (U 0 0) * U 0 0 := mul_comm _ _
  have hq : U 0 1 * starRingEnd ℂ (U 0 1) = starRingEnd ℂ (U 0 1) * U 0 1 := mul_comm _ _
  have hr : U 1 0 * starRingEnd ℂ (U 1 0) = U 0 1 * starRingEnd ℂ (U 0 1) := by
    calc
      U 1 0 * starRingEnd ℂ (U 1 0) = starRingEnd ℂ (U 1 0) * U 1 0 := mul_comm _ _
      _ = 1 - starRingEnd ℂ (U 0 0) * U 0 0 := by linear_combination c00
      _ = 1 - U 0 0 * starRingEnd ℂ (U 0 0) := by rw [hp]
      _ = U 0 1 * starRingEnd ℂ (U 0 1) := by linear_combination -r00
  have hs : U 1 1 * starRingEnd ℂ (U 1 1) = U 0 0 * starRingEnd ℂ (U 0 0) := by
    have c11 := col_unitary U hU' 1 1; simp at c11
    calc
      U 1 1 * starRingEnd ℂ (U 1 1) = starRingEnd ℂ (U 1 1) * U 1 1 := mul_comm _ _
      _ = 1 - starRingEnd ℂ (U 0 1) * U 0 1 := by linear_combination c11
      _ = 1 - U 0 1 * starRingEnd ℂ (U 0 1) := by rw [hq]
      _ = U 0 0 * starRingEnd ℂ (U 0 0) := by linear_combination -r00
  have hM01 : U 0 0 * b 0 * starRingEnd ℂ (U 1 0) + U 0 1 * b 1 * starRingEnd ℂ (U 1 1) =
      (U 0 0 * starRingEnd ℂ (U 1 0)) * (b 0 - b 1) := by
    linear_combination (b 1) * r01
  have hM10 : U 1 0 * b 0 * starRingEnd ℂ (U 0 0) + U 1 1 * b 1 * starRingEnd ℂ (U 0 1) =
      (U 1 0 * starRingEnd ℂ (U 0 0)) * (b 0 - b 1) := by
    linear_combination (b 1) * r10
  have hprod : (U 0 0 * starRingEnd ℂ (U 1 0)) * (U 1 0 * starRingEnd ℂ (U 0 0)) =
      (U 0 0 * starRingEnd ℂ (U 0 0)) * (U 0 1 * starRingEnd ℂ (U 0 1)) := by
    calc
      (U 0 0 * starRingEnd ℂ (U 1 0)) * (U 1 0 * starRingEnd ℂ (U 0 0))
          = (U 0 0 * starRingEnd ℂ (U 0 0)) * (U 1 0 * starRingEnd ℂ (U 1 0)) := by ring
      _ = (U 0 0 * starRingEnd ℂ (U 0 0)) * (U 0 1 * starRingEnd ℂ (U 0 1)) := by rw [hr]
  rw [det_fin_two]
  simp only [Matrix.add_apply, diagonal_apply, mul_diag_star_apply]
  simp
  let t := U 0 0 * starRingEnd ℂ (U 0 0)
  let u := U 0 1 * starRingEnd ℂ (U 0 1)
  have hM00 : U 0 0 * b 0 * starRingEnd ℂ (U 0 0) + U 0 1 * b 1 * starRingEnd ℂ (U 0 1) =
      t * b 0 + u * b 1 := by ring
  have hM11 : U 1 0 * b 0 * starRingEnd ℂ (U 1 0) + U 1 1 * b 1 * starRingEnd ℂ (U 1 1) =
      u * b 0 + t * b 1 := by
    rw [show U 1 0 * b 0 * starRingEnd ℂ (U 1 0) = (U 1 0 * starRingEnd ℂ (U 1 0)) * b 0 by ring,
      show U 1 1 * b 1 * starRingEnd ℂ (U 1 1) = (U 1 1 * starRingEnd ℂ (U 1 1)) * b 1 by ring,
      hr, hs]
  rw [hM00, hM11, hM01, hM10]
  have hu : u = 1 - t := eq_sub_of_add_eq' r00
  rw [hu]
  have hprod' :
      (U 0 0 * starRingEnd ℂ (U 1 0)) * (U 1 0 * starRingEnd ℂ (U 0 0)) = t * (1 - t) := by
    rw [hprod]
    change t * u = t * (1 - t)
    rw [hu]
  rw [show
      U 0 0 * starRingEnd ℂ (U 1 0) * (b 0 - b 1) *
        (U 1 0 * starRingEnd ℂ (U 0 0) * (b 0 - b 1)) =
      ((U 0 0 * starRingEnd ℂ (U 1 0)) * (U 1 0 * starRingEnd ℂ (U 0 0))) *
        (b 0 - b 1) ^ 2 by ring, hprod']
  rw [show U 0 0 * starRingEnd ℂ (U 0 0) = t from rfl,
    show U 0 1 * starRingEnd ℂ (U 0 1) = u from rfl, hu]
  ring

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

@[category API, AMS 15]
lemma combo_mem_convexHull {x y : ℂ} {s : Set ℂ} (hx : x ∈ s) (hy : y ∈ s)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1) :
    (α : ℂ) * x + (β : ℂ) * y ∈ convexHull ℝ s := by
  have hseg : (α : ℂ) * x + (β : ℂ) * y ∈ segment ℝ x y :=
    ⟨α, β, hα, hβ, hsum, by simp [Complex.real_smul]⟩
  have hsub : ({x, y} : Set ℂ) ⊆ s := by
    intro z hz
    rcases hz with hz | hz
    · exact hz ▸ hx
    · exact hz ▸ hy
  exact convexHull_mono hsub (by rwa [convexHull_pair])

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

/-- The conjecture holds for $n=2$. -/
@[category test, AMS 15]
theorem determinantal_conjecture.variants.fin_two (a b : Fin 2 → ℂ)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (diagonal a + (U : Matrix (Fin 2) (Fin 2) ℂ) * diagonal b *
        star (U : Matrix (Fin 2) (Fin 2) ℂ)).det ∈
      convexHull ℝ (permutationProducts a b) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := U
  have hU : M * star M = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hdet := det_two a b M hU
  have hrow := row_unitary M hU 0 0
  simp at hrow
  let α : ℝ := Complex.normSq (M 0 0)
  let β : ℝ := Complex.normSq (M 0 1)
  have hα : 0 ≤ α := Complex.normSq_nonneg _
  have hβ : 0 ≤ β := Complex.normSq_nonneg _
  have hsum : α + β = 1 := by
    have hα' : (α : ℂ) = M 0 0 * starRingEnd ℂ (M 0 0) := by
      simp [α, Complex.normSq_eq_conj_mul_self, mul_comm]
    have hβ' : (β : ℂ) = M 0 1 * starRingEnd ℂ (M 0 1) := by
      simp [β, Complex.normSq_eq_conj_mul_self, mul_comm]
    have : ((α + β : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_add, hα', hβ', hrow]
    exact Complex.ofReal_injective this
  have hzid : (a 0 + b 0) * (a 1 + b 1) ∈ permutationProducts a b := ⟨1, by simp [Fin.prod_univ_two]⟩
  have hzswap : (a 0 + b 1) * (a 1 + b 0) ∈ permutationProducts a b :=
    ⟨Equiv.swap 0 1, by simp [Fin.prod_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right]⟩
  have hnorm0 : M 0 0 * starRingEnd ℂ (M 0 0) = (α : ℂ) := by
    simp [α, Complex.normSq_eq_conj_mul_self, mul_comm]
  have hnorm1 : M 0 1 * starRingEnd ℂ (M 0 1) = (β : ℂ) := by
    simp [β, Complex.normSq_eq_conj_mul_self, mul_comm]
  change (diagonal a + M * diagonal b * star M).det ∈ convexHull ℝ (permutationProducts a b)
  rw [hdet, hnorm0, hnorm1]
  exact combo_mem_convexHull hzid hzswap hα hβ hsum


end DeterminantalConjecture
