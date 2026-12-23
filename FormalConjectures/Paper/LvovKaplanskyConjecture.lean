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
# L'vov–Kaplansky Conjecture

The L'vov–Kaplansky conjecture (I. V. L'vov, *Dniester Notebook*, Problem 1.98, 1973; attributed
also to I. Kaplansky) asserts that for any multilinear noncommutative polynomial `p` of degree
`m ≥ 1` over an infinite field `K`, the image of `p` evaluated on the matrix algebra
`M_n(K)` is a vector subspace of `M_n(K)` — equivalently, one of `{0}`, the scalar matrices
`K · I_n`, the traceless matrices `sl_n(K)`, or all of `M_n(K)`.

The conjecture is proved for `n = 2` over quadratically closed fields (Kanel-Belov, Malev, and
Rowen, 2012; see Theorem 1.14 of the SIGMA survey) and remains open in general for `n ≥ 3`.

*References:*
- I. V. L'vov, *Dniester Notebook: Unsolved Problems in the Theory of Rings and Modules*, 4th ed.,
  Novosibirsk (1993), Problem 1.98.
- A. Kanel-Belov, S. Malev, and L. Rowen, *The images of non-commutative polynomials evaluated on
  2 × 2 matrices*, Proc. Amer. Math. Soc. **140** (2012), 465–478.
- A. Kanel-Belov, S. Malev, L. Rowen, and R. Yavich, *Evaluations of Noncommutative Polynomials on
  Algebras: Methods and Problems, and the L'vov–Kaplansky Conjecture*, SIGMA **16** (2020), 071,
  [arXiv:1909.07785](https://arxiv.org/abs/1909.07785).
-/

@[expose] public section

namespace LvovKaplanskyConjecture

/-- Evaluation of the multilinear noncommutative polynomial
`p(X₀, …, X_{m-1}) = ∑_{σ ∈ S_m} c(σ) · X_{σ(0)} X_{σ(1)} ⋯ X_{σ(m-1)}`
on an `m`-tuple of `n × n` matrices over `K`. -/
def evalMultilinear {K : Type*} [CommRing K] {n m : ℕ}
    (c : Equiv.Perm (Fin m) → K) (A : Fin m → Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  ∑ σ : Equiv.Perm (Fin m), c σ • ((List.finRange m).map (fun i => A (σ i))).prod

/-- The image of a multilinear noncommutative polynomial evaluated on `M_n(K)`. -/
def multilinearImage {K : Type*} [CommRing K] (n : ℕ) {m : ℕ}
    (c : Equiv.Perm (Fin m) → K) : Set (Matrix (Fin n) (Fin n) K) :=
  Set.range (evalMultilinear (n := n) c)

/-- The set of scalar `n × n` matrices `K · I_n`. -/
def scalarMatrices (K : Type*) [CommRing K] (n : ℕ) : Set (Matrix (Fin n) (Fin n) K) :=
  Set.range (fun a : K => a • (1 : Matrix (Fin n) (Fin n) K))

/-- The set of traceless `n × n` matrices `sl_n(K) = {M ∈ M_n(K) | tr(M) = 0}`. -/
def tracelessMatrices (K : Type*) [CommRing K] (n : ℕ) : Set (Matrix (Fin n) (Fin n) K) :=
  {M : Matrix (Fin n) (Fin n) K | M.trace = 0}

/--
**L'vov–Kaplansky Conjecture** (four-set classification):

For any infinite field `K`, any `n : ℕ`, any `m ≥ 1`, and any multilinear
noncommutative polynomial `p` of degree `m` over `K`, the image of `p` on `M_n(K)` is one of:
`{0}`, the scalar matrices `K · I_n`, the traceless matrices `sl_n(K)`, or all of `M_n(K)`.
-/
@[category research open, AMS 15 16]
theorem lvov_kaplansky_conjecture {K : Type*} [Field K] [Infinite K] {n m : ℕ}
    (hm : 1 ≤ m) (c : Equiv.Perm (Fin m) → K) :
    multilinearImage n c = {0} ∨
    multilinearImage n c = scalarMatrices K n ∨
    multilinearImage n c = tracelessMatrices K n ∨
    multilinearImage n c = Set.univ := by
  sorry

/--
**L'vov–Kaplansky Conjecture** (vector subspace formulation):

For any infinite field `K`, any `n : ℕ`, any `m ≥ 1`, and any multilinear
noncommutative polynomial `p` of degree `m` over `K`, the image of `p` on `M_n(K)` is a
`K`-linear subspace of `M_n(K)`.
-/
@[category research open, AMS 15 16]
theorem lvov_kaplansky_conjecture.variants.is_subspace {K : Type*} [Field K] [Infinite K]
    {n m : ℕ} (hm : 1 ≤ m) (c : Equiv.Perm (Fin m) → K) :
    ∃ V : Submodule K (Matrix (Fin n) (Fin n) K),
      (V : Set (Matrix (Fin n) (Fin n) K)) = multilinearImage n c := by
  sorry

/-- The zero multilinear polynomial has image `{0}`. -/
@[category test, AMS 15 16]
theorem multilinearImage_zero {K : Type*} [CommRing K] (n m : ℕ) :
    multilinearImage n (0 : Equiv.Perm (Fin m) → K) = {0} := by
  ext M
  simp [multilinearImage, evalMultilinear, eq_comm]

/-- The degree-1 identity polynomial `p(X) = X` has image `Set.univ`. -/
@[category test, AMS 15 16]
theorem multilinearImage_id {K : Type*} [CommRing K] (n : ℕ) :
    multilinearImage n (fun _ : Equiv.Perm (Fin 1) => (1 : K)) = Set.univ := by
  ext M
  simp only [multilinearImage, Set.mem_range, Set.mem_univ, iff_true]
  refine ⟨fun _ => M, ?_⟩
  have hfr : List.finRange 1 = [0] := rfl
  simp [evalMultilinear, hfr]

/-- The commutator polynomial `[X, Y] = X Y - Y X` represented as a multilinear polynomial of
degree 2. -/
def commutatorCoeffs (K : Type*) [CommRing K] : Equiv.Perm (Fin 2) → K :=
  fun σ => if σ = 1 then 1 else -1

@[category API, AMS 15 16]
lemma evalMultilinear_commutator {K : Type*} [CommRing K] {n : ℕ}
    (A : Fin 2 → Matrix (Fin n) (Fin n) K) :
    evalMultilinear (commutatorCoeffs K) A = A 0 * A 1 - A 1 * A 0 := by
  have h1 : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hfr : List.finRange 2 = [0, 1] := rfl
  simp only [evalMultilinear, huniv, Finset.sum_pair h1, commutatorCoeffs, ↓reduceIte,
    h1.symm, one_smul, neg_smul, hfr, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
    sub_eq_add_neg]

/-- Every value of the commutator polynomial `[X, Y] = X Y - Y X` on `M_n(K)` is traceless. -/
@[category test, AMS 15 16]
theorem multilinearImage_commutator_subset_traceless {K : Type*} [CommRing K] (n : ℕ) :
    multilinearImage n (commutatorCoeffs K) ⊆ tracelessMatrices K n := by
  rintro M ⟨A, rfl⟩
  rw [evalMultilinear_commutator]
  change (A 0 * A 1 - A 1 * A 0).trace = 0
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Over any field `K`, the image of the commutator polynomial `[X, Y]` on `M_2(K)` is
precisely `sl_2(K)`. -/
@[category test, AMS 15 16]
theorem multilinearImage_commutator_fin_two {K : Type*} [Field K] :
    multilinearImage 2 (commutatorCoeffs K) = tracelessMatrices K 2 := by
  apply Set.Subset.antisymm (multilinearImage_commutator_subset_traceless 2)
  intro M hM
  have htr : M 0 0 + M 1 1 = 0 := by
    simpa [tracelessMatrices, Matrix.trace, Fin.sum_univ_two] using hM
  have h11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right htr
  by_cases hb : M 0 1 = 0
  · refine ⟨![Matrix.of ![![0, 0], ![1, 0]], Matrix.of ![![M 1 0, -M 0 0], ![0, 0]]], ?_⟩
    rw [evalMultilinear_commutator]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, h11]
  · refine ⟨![Matrix.of ![![0, 1], ![-(M 1 0 / M 0 1), 0]],
        Matrix.of ![![0, 0], ![M 0 0, M 0 1]]], ?_⟩
    rw [evalMultilinear_commutator]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11]
    field_simp [hb]

/-- For `n = 1` and `m ≥ 1` over any field `K`, the image of any multilinear polynomial on
`M_1(K)` is either `{0}` or `Set.univ`. -/
@[category test, AMS 15 16]
theorem lvov_kaplansky_conjecture_fin_one {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (c : Equiv.Perm (Fin m) → K) :
    multilinearImage 1 c = {0} ∨ multilinearImage 1 c = Set.univ := by
  have hprod : ∀ (σ : Equiv.Perm (Fin m)) (A : Fin m → Matrix (Fin 1) (Fin 1) K),
      ((List.finRange m).map (fun i => A (σ i))).prod 0 0 = ∏ i : Fin m, A i 0 0 := by
    intro σ A
    have hmul : ∀ (l : List (Matrix (Fin 1) (Fin 1) K)),
        l.prod 0 0 = (l.map (fun X => X 0 0)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons X xs ih =>
        simp [Matrix.mul_apply, ih]
    rw [hmul, List.map_map]
    have hfin : ((List.finRange m).map (fun i => A (σ i) 0 0)).prod =
        ∏ i : Fin m, A (σ i) 0 0 :=
      (Fin.prod_univ_def (fun i => A (σ i) 0 0)).symm
    change ((List.finRange m).map (fun i => A (σ i) 0 0)).prod = _
    rw [hfin]
    exact Equiv.prod_comp σ (fun i => A i 0 0)
  have heval : ∀ (A : Fin m → Matrix (Fin 1) (Fin 1) K),
      evalMultilinear c A 0 0 = (∑ σ : Equiv.Perm (Fin m), c σ) * ∏ i : Fin m, A i 0 0 := by
    intro A
    simp only [evalMultilinear, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hprod,
      ← Finset.sum_mul]
  by_cases hsum : (∑ σ : Equiv.Perm (Fin m), c σ) = 0
  · left
    ext M
    simp only [multilinearImage, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨A, rfl⟩
      ext i j
      fin_cases i; fin_cases j
      change evalMultilinear c A 0 0 = 0
      rw [heval, hsum, zero_mul]
    · rintro rfl
      refine ⟨fun _ => 0, ?_⟩
      ext i j
      fin_cases i; fin_cases j
      change evalMultilinear c (fun _ => 0) 0 0 = 0
      rw [heval, hsum, zero_mul]
  · right
    ext M
    simp only [multilinearImage, Set.mem_range, Set.mem_univ, iff_true]
    let i₀ : Fin m := ⟨0, hm⟩
    let A : Fin m → Matrix (Fin 1) (Fin 1) K :=
      fun i => if i = i₀ then ((∑ σ : Equiv.Perm (Fin m), c σ)⁻¹ * M 0 0) • 1 else 1
    refine ⟨A, ?_⟩
    ext i j
    fin_cases i; fin_cases j
    change evalMultilinear c A 0 0 = M 0 0
    have hA : (∏ k : Fin m, A k 0 0) = (∑ σ : Equiv.Perm (Fin m), c σ)⁻¹ * M 0 0 := by
      rw [Finset.prod_eq_single i₀]
      · simp [A]
      · intro k _ hk
        simp [A, hk]
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    rw [heval, hA, ← mul_assoc, mul_inv_cancel₀ hsum, one_mul]

end LvovKaplanskyConjecture
