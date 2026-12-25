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
# Hadamard's conjecture

*References:*
 - [Wikipedia](https://en.wikipedia.org/wiki/Hadamard_matrix#Hadamard_conjecture)
 - [Tao's optimization constant 23a](https://teorth.github.io/optimizationproblems/constants/23a.html)
 - [Résolution d'une question relative aux déterminants](https://gallica.bnf.fr/ark:/12148/bpt6k486252g/f400.image.r) by *Jacques Hadamard*,  Bull. des sciences math., p.245, 1893
-/

@[expose] public section

namespace Hadamard

/--
A square matrix $M$ with $±1$-entries that satisfies the equality $|M| ≤ n^\frac{n}{2}$ is called a *Hadamard matrix*.
-/
def IsHadamard {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
    (∀ (i j : Fin n), M i j ∈ ({1, -1} : Finset ℝ)) ∧
    |M.det| = n ^ ((n : ℝ) / 2)

/--
Equivalently, a square matrix $M$ with $±1$-entries $|A| ≤ n^\frac{n}{2}.$ if it satisfies the equality
$M^TM = n \cdot 1$, where $1$ denotes the unit matrix.
-/
def IsHadamard' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
    (∀ (i j : Fin n), M i j ∈ ({1, -1} : Finset ℝ)) ∧
    M.transpose * M = ↑n

/--
Both definitions are equivalent.

TODO(firsching): complete and golf the proof
-/
@[category test, AMS 15]
theorem isHadamard_equiv_isHadamard' (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : IsHadamard' M ↔ IsHadamard M := by
  simp [IsHadamard, IsHadamard']
  intro h
  let N := M.transpose * M
  constructor
  · intro h
    have h_det : (M.transpose * M).det = n^((n : ℝ)) := by
      have : Matrix.diagonal (fun x : Fin n => (n : ℝ)) = (n : Matrix (Fin n) (Fin n) ℝ) := by
        rfl
      rw [h, ← this]
      norm_num
    simp only [Matrix.det_mul, Matrix.det_transpose] at h_det
    rw [← Real.sqrt_mul_self_eq_abs M.det, h_det]
    have : √(↑n ^ (n : ℝ)) = (↑n ^ (n : ℝ)) ^ ((1 : ℝ)/2) := by
      rw [Real.rpow_div_two_eq_sqrt]
      · simp only [Real.rpow_natCast, Real.rpow_one]
      · simp only [Real.rpow_natCast, Nat.cast_nonneg, pow_nonneg]
    rw [this]
    simp
    refine ((fun {x y z} hx hy hz ↦ (Real.eq_rpow_inv hx hy hz).mpr) ?_ ?_ ?_ ?_).symm
    · exact Real.rpow_nonneg (Nat.cast_nonneg' n) _
    · simp only [Nat.cast_nonneg, pow_nonneg]
    · norm_num
    · rw [← Real.rpow_mul <| Nat.cast_nonneg' n]
      norm_num
  · intro hdet
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact Subsingleton.elim _ _
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hN_eq : N = M.conjTranspose * M := by
      simp [N, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hN : N.IsHermitian := hN_eq ▸ Matrix.isHermitian_conjTranspose_mul_self M
    have hN_psd : N.PosSemidef := hN_eq ▸ Matrix.posSemidef_conjTranspose_mul_self M
    have h_eig_nonneg : ∀ i, 0 ≤ hN.eigenvalues i :=
      (hN.posSemidef_iff_eigenvalues_nonneg).mp hN_psd
    have h_diag : ∀ i, N i i = (n : ℝ) := by
      intro i
      simp only [N, Matrix.mul_apply, Matrix.transpose_apply]
      have hsq : ∀ k : Fin n, M k i * M k i = 1 := fun k => by
        rcases h k i with hk | hk <;> simp [hk]
      simp [hsq]
    have h_sum : ∑ i : Fin n, hN.eigenvalues i = (n : ℝ) * n := by
      have ht : N.trace = ∑ i : Fin n, hN.eigenvalues i := by
        simpa using hN.trace_eq_sum_eigenvalues
      rw [← ht, Matrix.trace]
      simp [h_diag]
    have h_prod : ∏ i : Fin n, hN.eigenvalues i = (n : ℝ) ^ n := by
      have hd : N.det = ∏ i : Fin n, hN.eigenvalues i := by
        simpa using hN.det_eq_prod_eigenvalues
      rw [← hd]
      simp only [N, Matrix.det_mul, Matrix.det_transpose]
      have hsq : M.det * M.det = |M.det| ^ 2 := by rw [sq_abs, sq]
      rw [hsq, hdet, ← Real.rpow_natCast ((n : ℝ) ^ ((n : ℝ) / 2)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg n)]
      have h2 : (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) := by push_cast; ring
      rw [h2, Real.rpow_natCast]
    have h_eig_pos : ∀ i, 0 < hN.eigenvalues i := by
      intro i
      refine lt_of_le_of_ne (h_eig_nonneg i) (fun h0 => ?_)
      have hprod0 : ∏ j : Fin n, hN.eigenvalues j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
      rw [h_prod] at hprod0
      exact (pow_pos hn n).ne' hprod0
    have h_eig_eq : ∀ i, hN.eigenvalues i = (n : ℝ) := by
      have hsum : ∑ i : Fin n,
          (hN.eigenvalues i / n - 1 - Real.log (hN.eigenvalues i / n)) = 0 := by
        have hlog_sum : ∑ i : Fin n, Real.log (hN.eigenvalues i / n) = 0 := by
          rw [← Real.log_prod (fun i _ => (div_pos (h_eig_pos i) hn).ne'),
            Finset.prod_div_distrib, h_prod, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, div_self (pow_pos hn n).ne', Real.log_one]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, h_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          mul_div_cancel_left₀ _ hn.ne', sub_self, hlog_sum, sub_zero]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos (h_eig_pos i) hn))).mp hsum
      intro i
      have hi : Real.log (hN.eigenvalues i / n) = hN.eigenvalues i / n - 1 :=
        (sub_eq_zero.mp (hzero i (Finset.mem_univ i))).symm
      by_contra hne
      have hne1 : hN.eigenvalues i / n ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hn.ne').mp h1)
      exact (Real.log_lt_sub_one_of_pos (div_pos (h_eig_pos i) hn) hne1).ne hi
    have hspec := hN.spectral_theorem
    have hdiag_eq : Matrix.diagonal (RCLike.ofReal ∘ hN.eigenvalues) =
        (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      simp [Matrix.diagonal, Matrix.one_apply, h_eig_eq]
    rw [hdiag_eq, map_smul, map_one] at hspec
    simpa [N, Nat.cast_smul_eq_nsmul, nsmul_eq_mul] using hspec

/- Note: the conjecture was originally formulated by
Hadamard as a question: "For which values of $n=4k$ does
a Hadamard matrix exist." However the expectation seems
to be that all such matrices are Hadamard, and the
formalisation has been written with this in mind. -/

/--
There exists a Hadamard matrix for all $n = 4k$.
-/
@[category research open, AMS 15]
theorem HadamardConjecture (k : ℕ) : ∃ M, IsHadamard (n := 4 * k) M := by
  sorry

/--
The **smallest unsolved order** of the Hadamard conjecture: the smallest $n = 4k$ such that there
is no Hadamard matrix of order $n$, or $\infty$ if there is none.
-/
@[optimization_constant "23a"]
noncomputable def hadamardConstant : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ¬ ∃ M, IsHadamard (n := 4 * k) M), (4 * k : ℕ∞)

@[category test, AMS 15]
theorem exists_hadamard_zero : ∃ M, IsHadamard (n := 0) M := by
  use 0
  simp [IsHadamard]

/--
Hadamard constructs a 12 x 12 matrix ...
-/
def H12 : Matrix (Fin 12) (Fin 12) ℝ :=
!![  1,  1,  1,   1,  1,  1,   1,  1,  1,   1,  1,  1;
     1,  1,  1,  -1, -1, -1,  -1, -1, -1,   1,  1,  1;
     1,  1,  1,  -1, -1, -1,   1,  1,  1,  -1, -1, -1;
     1, -1, -1,   1, -1, -1,  -1,  1,  1,  -1,  1,  1;
     1, -1, -1,  -1,  1, -1,   1, -1,  1,   1, -1,  1;
     1, -1, -1,  -1, -1,  1,   1,  1, -1,   1,  1, -1;
     1, -1,  1,  -1,  1,  1,  -1,  1, -1,  -1, -1,  1;
     1, -1,  1,   1, -1,  1,  -1, -1,  1,   1, -1, -1;
     1, -1,  1,   1,  1, -1,   1, -1, -1,  -1,  1, -1;
     1,  1, -1,  -1,  1,  1,  -1, -1,  1,  -1,  1, -1;
     1,  1, -1,   1, -1,  1,   1, -1, -1,  -1, -1,  1;
     1,  1, -1,   1,  1, -1,  -1,  1, -1,   1, -1, -1 ]
/--
which satisfies the condition.
-/
@[category test, AMS 15]
theorem isHadamard_H12 : IsHadamard H12 := by
  have h : H12.transpose * H12 = (12 : ℝ) • 1 := by
    rw [← Matrix.ext_iff]
    norm_num +decide [Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_succ, H12,
      Matrix.one_apply]
  have hd : H12.det ^ 2 = 12 ^ 12 := by simpa [Matrix.det_smul, ← sq] using congrArg Matrix.det h
  refine ⟨by simp [Fin.forall_fin_succ, H12], ?_⟩
  rw [← Real.sqrt_sq_eq_abs, hd]
  norm_num

set_option linter.style.formal_proof_palomar false in
/--
For all $k ≤ 166$, it is known there that there is a Hadamard matrix of size $4 * k$.
So `hadamardConstant` is at least $668$.
-/
@[category research solved, AMS 15, formal_proof using lean4 at
  "https://github.com/lefttosolve2/open-math-agents/blob/de3fa1681c657994363041b7cb8841b8288b7a61/proofs/Hadamard.HadamardConjecture.variants.first_cases.lean#L1206"]
theorem HadamardConjecture.variants.first_cases : 668 ≤ hadamardConstant := by
  sorry

/--
There exists a Hadamard matrix of order $668 = 4 * 167$, so `hadamardConstant` is larger
than $668$.

See the [order-668 construction](https://x.com/__alpoge__/status/2087504785952182273)
by Levent Alpöge et al. (2026).
-/
@[category research solved, AMS 15, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-08-17-000002&version=1"]
theorem HadamardConjecture.variants.«167» : 668 < hadamardConstant := by
  sorry

end Hadamard
