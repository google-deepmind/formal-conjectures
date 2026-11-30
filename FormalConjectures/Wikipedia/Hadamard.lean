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
 - [Williamson conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Williamson_conjecture)
 - [Wi44] Williamson, J., *Hadamard's determinant theorem and the sum of four squares*. Duke Math. J.
   11 (1944), 65-81.
 - [Do93] Đoković, D. Ž., *Williamson matrices of order $4n$ for $n = 33, 35, 39$*. Discrete Math.
   115 (1993), 267-271.
 - [HKT08] Holzmann, W. H., Kharaghani, H. and Tayfeh-Rezaie, B., *Williamson matrices up to order
   59*. Des. Codes Cryptogr. 46 (2008), 343-352.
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
  · sorry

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

/--
For all $k ≤ 166$, it is known there that there is a Hadamard matrix of size $4 * k$.
So `hadamardConstant` is at least $668$.
-/
@[category research solved, AMS 15]
theorem HadamardConjecture.variants.first_cases : 668 ≤ hadamardConstant := by
  sorry

/--
The smallest order for which no Hadamard matrix is presently known is $668 = 4 * 167$.
Is `hadamardConstant` larger than $668$?
-/
@[category research open, AMS 15]
theorem HadamardConjecture.variants.«167» : 668 < hadamardConstant := by
  sorry

/--
Four circulant matrices $A, B, C, D$ of order $m$, with first rows `a`, `b`, `c`, `d`, are
*Williamson matrices* if they are symmetric, have entries $\pm 1$, and satisfy
$A^2 + B^2 + C^2 + D^2 = 4m I_m$. Circulant matrices commute (`Matrix.circulant_mul_comm`), so the
four matrices commute pairwise.
-/
def IsWilliamson {m : ℕ} (a b c d : Fin m → ℤ) : Prop :=
  (∀ i, a i = 1 ∨ a i = -1) ∧ (∀ i, b i = 1 ∨ b i = -1) ∧
    (∀ i, c i = 1 ∨ c i = -1) ∧ (∀ i, d i = 1 ∨ d i = -1) ∧
    (Matrix.circulant a).IsSymm ∧ (Matrix.circulant b).IsSymm ∧
    (Matrix.circulant c).IsSymm ∧ (Matrix.circulant d).IsSymm ∧
    Matrix.circulant a * Matrix.circulant a + Matrix.circulant b * Matrix.circulant b +
        Matrix.circulant c * Matrix.circulant c + Matrix.circulant d * Matrix.circulant d =
      (4 * m : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)

instance {m : ℕ} (a b c d : Fin m → ℤ) : Decidable (IsWilliamson a b c d) := by
  unfold IsWilliamson Matrix.IsSymm
  infer_instance

/-- Williamson matrices of order $1$: four copies of the $1 \times 1$ matrix $(1)$. -/
@[category test, AMS 5 15]
theorem isWilliamson_one : IsWilliamson (m := 1) 1 1 1 1 := by
  decide

/-- Williamson matrices of order $2$. -/
@[category test, AMS 5 15]
theorem isWilliamson_two : IsWilliamson ![1, 1] ![1, 1] ![1, -1] ![1, -1] := by
  decide

/-- Williamson matrices of order $3$: $A = J$ and $B = C = D = 2I - J$, where $J$ is the all-ones
matrix. -/
@[category test, AMS 5 15]
theorem isWilliamson_three : IsWilliamson ![1, 1, 1] ![1, -1, -1] ![1, -1, -1] ![1, -1, -1] := by
  decide

/-- The square condition fails for $A = B = J$ and $C = D = 2I - J$ of order $3$. -/
@[category test, AMS 5 15]
theorem not_isWilliamson_three :
    ¬ IsWilliamson ![1, 1, 1] ![1, 1, 1] ![1, -1, -1] ![1, -1, -1] := by
  decide

/--
Williamson [Wi44]: if $A, B, C, D$ are Williamson matrices of order $m$, then
$$\begin{pmatrix} A & B & C & D \\ -B & A & -D & C \\ -C & D & A & -B \\ -D & -C & B & A
\end{pmatrix}$$
is a Hadamard matrix of order $4m$.
-/
@[category textbook, AMS 5 15]
theorem IsWilliamson.exists_isHadamard' {m : ℕ} {a b c d : Fin m → ℤ}
    (h : IsWilliamson a b c d) : ∃ M, IsHadamard' (n := 4 * m) M := by
  sorry

/-- There are no Williamson matrices of order $35$ [Do93]. -/
@[category research solved, AMS 5 15]
theorem HadamardConjecture.variants.williamson_35 :
    ¬ ∃ a b c d : Fin 35 → ℤ, IsWilliamson a b c d := by
  sorry

/--
**The Williamson conjecture** states that Williamson matrices exist for every order $m \ge 1$. By
`IsWilliamson.exists_isHadamard'` it would imply the Hadamard conjecture. Đoković [Do93] showed by an
exhaustive computer search that there are no Williamson matrices of order $35$, so the conjecture is
false.
-/
@[category research solved, AMS 5 15]
theorem HadamardConjecture.variants.williamson :
    ¬ ∀ m : ℕ, 0 < m → ∃ a b c d : Fin m → ℤ, IsWilliamson a b c d :=
  fun h ↦ HadamardConjecture.variants.williamson_35 (h 35 (by norm_num))

/-- There are no Williamson matrices of orders $47$, $53$ and $59$ [HKT08]. -/
@[category research solved, AMS 5 15]
theorem HadamardConjecture.variants.williamson_47_53_59 :
    ∀ m ∈ ({47, 53, 59} : Finset ℕ), ¬ ∃ a b c d : Fin m → ℤ, IsWilliamson a b c d := by
  sorry

end Hadamard
