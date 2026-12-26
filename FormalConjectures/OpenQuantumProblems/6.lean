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
# Open Quantum Problem 6: Nice error bases

**Problem:** A *unitary error basis* on $\mathbb{C}^d$ is a family of $d^2$ unitary $d \times d$
matrices that are pairwise orthogonal under the Hilbert–Schmidt inner product
$\mathrm{tr}(U_i^\dagger U_j) = d\,\delta_{ij}$. A *nice error basis* (Knill [Kn96]) is a unitary
error basis $\{U_g\}_{g \in G}$ indexed by a finite group $G$ of order $d^2$ such that $U_1 = I$
and $U_g U_h = \omega(g, h)\, U_{gh}$ for unit-modulus phases $\omega(g, h) \in \mathbb{C}$.

Is every nice error basis equivalent (as a unitary error basis, i.e., up to left and right
unitary multiplication, unit-modulus scalar factors, and relabeling) to a *shift-and-multiply*
basis? A shift-and-multiply basis (Werner [We01]) is built from a Latin square of permutation
matrices and a family of complex Hadamard matrices. Every shift-and-multiply basis consists of
*monomial* matrices (each having exactly one nonzero entry in each row and column), though the
converse fails in general.

Klappenecker and Rötteler [KR03] solved this problem negatively: there exist nice error bases
that are not equivalent to any shift-and-multiply basis (and in fact are not even unitarily
conjugable to monomial matrices).

*References:*
- Open Quantum Problems, Problem 6:
  <https://oqp.iqoqi.oeaw.ac.at/nice-error-bases>
- Solved Quantum Problems list:
  <https://oqp.iqoqi.oeaw.ac.at/solved-quantum-problems>
- Formal Conjectures issue #3412:
  <https://github.com/google-deepmind/formal-conjectures/issues/3412>
- O. Krüger and R. F. Werner,
  *Some Open Problems in Quantum Information Theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166) (2005).
- [Kn96] E. Knill,
  *Group Representations, Error Bases and Quantum Codes*,
  [arXiv:quant-ph/9608049](https://arxiv.org/abs/quant-ph/9608049) (1996).
- [We01] R. F. Werner,
  *All Teleportation and Dense Coding Schemes*,
  J. Phys. A: Math. Gen. 34, 7081 (2001),
  [arXiv:quant-ph/0003070](https://arxiv.org/abs/quant-ph/0003070).
- A. Klappenecker and M. Rötteler,
  *Beyond Stabilizer Codes I: Nice Error Bases*,
  IEEE Trans. Inform. Theory 48, 2392–2395 (2002),
  [arXiv:quant-ph/0010082](https://arxiv.org/abs/quant-ph/0010082).
- [KR03] A. Klappenecker and M. Rötteler,
  *On the Monomiality of Nice Error Bases*,
  IEEE Trans. Inform. Theory 51, 1084–1089 (2005),
  [arXiv:quant-ph/0301078](https://arxiv.org/abs/quant-ph/0301078).
-/

@[expose] public section

open scoped Matrix

namespace OpenQuantumProblem6

/-- A family of $d \times d$ unitary matrices indexed by a finite type $\iota$ of cardinality $d^2$
is a **unitary error basis** if its elements are orthogonal under the Hilbert–Schmidt inner
product: $\mathrm{tr}(U_i^\dagger U_j) = d\,\delta_{ij}$. -/
def IsUnitaryErrorBasis {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : ι → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  Fintype.card ι = d ^ 2 ∧
  ∀ i j : ι,
    ((U i : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U j : Matrix (Fin d) (Fin d) ℂ)).trace =
      if i = j then (d : ℂ) else 0

/-- A **nice error basis** (Knill [Kn96]) on $\mathbb{C}^d$ is a unitary error basis indexed by a
finite group $G$ of order $d^2$ satisfying $U_1 = I$ and $U_g U_h = \omega(g, h) U_{gh}$ for
scalar phases $\omega(g, h) \in \mathbb{C}$ of modulus $1$. -/
def IsNiceErrorBasis {d : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (U : G → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  IsUnitaryErrorBasis U ∧
  (U 1 : Matrix (Fin d) (Fin d) ℂ) = 1 ∧
  ∀ g h : G, ∃ ω : ℂ, ‖ω‖ = 1 ∧
    (U g : Matrix (Fin d) (Fin d) ℂ) * (U h : Matrix (Fin d) (Fin d) ℂ) =
      ω • (U (g * h) : Matrix (Fin d) (Fin d) ℂ)

/-- A $d \times d$ complex matrix is **monomial** (generalized permutation matrix) if each row
and each column has exactly one nonzero entry, i.e., $M_{i,j} = \delta_{j,\sigma(i)} c_i$ for a
permutation $\sigma$ and nonzero scalars $c_i$. -/
def IsMonomialMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin d)) (c : Fin d → ℂ),
    (∀ i, c i ≠ 0) ∧ ∀ i j, M i j = if j = σ i then c i else 0

/-- A family of unitary matrices is **monomial** if there exists a single unitary change of basis
$V$ conjugating every matrix in the family to a monomial matrix. Every shift-and-multiply basis
consists of monomial matrices, whereas a monomial unitary error basis need not be equivalent to a
shift-and-multiply basis. -/
def IsMonomialBasis {d : ℕ} {ι : Type} (U : ι → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∃ V : Matrix.unitaryGroup (Fin d) ℂ,
    ∀ i : ι,
      IsMonomialMatrix
        ((V : Matrix (Fin d) (Fin d) ℂ) * (U i : Matrix (Fin d) (Fin d) ℂ) *
          (V : Matrix (Fin d) (Fin d) ℂ)ᴴ)

/-- A $d \times d$ complex matrix $H$ is a **complex Hadamard matrix** if every entry has modulus $1$
and its rows are mutually orthogonal with squared norm $d$, i.e., $H H^\dagger = d I_d$. -/
def IsComplexHadamard {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i j : Fin d, ‖H i j‖ = 1) ∧ H * Hᴴ = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- The permutation of `Fin d` given by row `j` of a Latin square `L`. -/
noncomputable def latinSquareRowPerm {d : ℕ} (L : LatinSquare d) (j : Fin d) : Equiv.Perm (Fin d) :=
  Equiv.ofBijective (fun k => L.mat j k) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨L.row_injective j, rfl⟩)

/-- The permutation matrix $P_j$ associated to row `j` of a Latin square `L`, sending $|k\rangle$
to $|L(j, k)\rangle$, i.e., $(P_j)_{r,k} = \delta_{r, L(j,k)}$. Because `L` is a Latin square,
$\{P_j\}_{j < d}$ is a Latin square of permutation matrices whose supports partition
`Fin d × Fin d`. -/
noncomputable def latinSquarePermMatrix {d : ℕ} (L : LatinSquare d) (j : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  (latinSquareRowPerm L j)⁻¹.permMatrix ℂ

/-- Entry formula for `latinSquarePermMatrix L j`. -/
@[category API, AMS 5 15]
theorem latinSquarePermMatrix_apply {d : ℕ} (L : LatinSquare d) (j r k : Fin d) :
    latinSquarePermMatrix L j r k = if r = L.mat j k then 1 else 0 := by
  simp only [latinSquarePermMatrix, Equiv.Perm.permMatrix, Equiv.Perm.inv_def,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by simpa [latinSquareRowPerm] using (Equiv.symm_apply_eq _).mp h1) h2
  · exact absurd ((Equiv.symm_apply_eq (latinSquareRowPerm L j)).mpr
      (by simpa [latinSquareRowPerm] using h2)) h1
  · rfl

/-- The $(i, j)$-th matrix $E_{ij} = P_j \operatorname{diag}(H^{(j)}_{i,0}, \dots,
H^{(j)}_{i,d-1})$ of a shift-and-multiply basis determined by a Latin square `L` and a family
`H` of complex Hadamard matrices ([We01], [KR03]). -/
noncomputable def shiftAndMultiplyMatrix {d : ℕ} (L : LatinSquare d)
    (H : Fin d → Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  latinSquarePermMatrix L j * Matrix.diagonal (H j i)

/-- Entry formula for `shiftAndMultiplyMatrix L H i j`: $(E_{ij})_{r, k} = H^{(j)}_{i, k}$ if
$r = L(j, k)$, and $0$ otherwise. -/
@[category API, AMS 15 81]
theorem shiftAndMultiplyMatrix_apply {d : ℕ} (L : LatinSquare d)
    (H : Fin d → Matrix (Fin d) (Fin d) ℂ) (i j r k : Fin d) :
    shiftAndMultiplyMatrix L H i j r k = if r = L.mat j k then H j i k else 0 := by
  simp [shiftAndMultiplyMatrix, Matrix.mul_apply, latinSquarePermMatrix_apply,
    Matrix.diagonal_apply]

/-- Every matrix in a shift-and-multiply basis is unitary. -/
@[category API, AMS 15 81]
theorem shiftAndMultiplyMatrix_mem_unitaryGroup {d : ℕ} (L : LatinSquare d)
    (H : Fin d → Matrix (Fin d) (Fin d) ℂ) (hH : ∀ j, IsComplexHadamard (H j))
    (i j : Fin d) :
    shiftAndMultiplyMatrix L H i j ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext k k'
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    shiftAndMultiplyMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (L.mat j k)
    (fun r _ hr => by simp [hr])
    (fun hmem => absurd (Finset.mem_univ _) hmem)]
  simp only [ite_true]
  by_cases hk : k = k'
  · subst hk
    have hnorm : ‖H j i k‖ = 1 := (hH j).1 i k
    have hmul : (starRingEnd ℂ) (H j i k) * H j i k = 1 := by
      calc
        (starRingEnd ℂ) (H j i k) * H j i k = ((‖H j i k‖ : ℂ) ^ (2 : ℕ)) := by
          simpa using (Complex.conj_mul' (H j i k))
        _ = 1 := by simp [hnorm]
    simpa using hmul
  · have hne : L.mat j k ≠ L.mat j k' := fun h => hk (L.row_injective j h)
    simp [hk, hne]

/-- The **shift-and-multiply unitary error basis** associated with a Latin square `L` and a
family `H` of $d$ complex Hadamard matrices of order $d$ (Werner [We01], Klappenecker–Rötteler
[KR03]). -/
noncomputable def shiftAndMultiplyBasis {d : ℕ} (L : LatinSquare d)
    (H : Fin d → Matrix (Fin d) (Fin d) ℂ) (hH : ∀ j, IsComplexHadamard (H j)) :
    Fin d × Fin d → Matrix.unitaryGroup (Fin d) ℂ :=
  fun p => ⟨shiftAndMultiplyMatrix L H p.1 p.2, shiftAndMultiplyMatrix_mem_unitaryGroup L H hH p.1 p.2⟩

/-- Two families of $d \times d$ unitary matrices $U$ and $U'$ are **equivalent as unitary error
bases** (UEB-equivalent, [We01], [KR03]) if there exist unitary matrices $A, B \in U(d)$, a
bijection $e : \iota \simeq \kappa$ relabeling the index sets, and unit-modulus phases
$c_i \in \mathbb{C}$ ($|c_i| = 1$) such that $U'_{e(i)} = c_i A U_i B$ for all $i$. -/
def UEBEquiv {d : ℕ} {ι κ : Type*}
    (U : ι → Matrix.unitaryGroup (Fin d) ℂ)
    (U' : κ → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∃ (A B : Matrix.unitaryGroup (Fin d) ℂ) (e : ι ≃ κ) (c : ι → ℂ),
    (∀ i, ‖c i‖ = 1) ∧
    ∀ i : ι,
      (U' (e i) : Matrix (Fin d) (Fin d) ℂ) =
        c i • ((A : Matrix (Fin d) (Fin d) ℂ) * (U i : Matrix (Fin d) (Fin d) ℂ) *
          (B : Matrix (Fin d) (Fin d) ℂ))

/-- A family of unitary matrices is of **shift-and-multiply type** if it is UEB-equivalent to the
shift-and-multiply basis constructed from some Latin square of order $d$ and some family of $d$
complex Hadamard matrices of order $d$. -/
def IsShiftAndMultiplyBasis {d : ℕ} {ι : Type*}
    (U : ι → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∃ (L : LatinSquare d) (H : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (hH : ∀ j, IsComplexHadamard (H j)),
    UEBEquiv U (shiftAndMultiplyBasis L H hH)

/-- UEB equivalence is reflexive. -/
@[category API, AMS 15 81]
theorem UEBEquiv.refl {d : ℕ} {ι : Type*} (U : ι → Matrix.unitaryGroup (Fin d) ℂ) :
    UEBEquiv U U :=
  ⟨1, 1, Equiv.refl ι, fun _ => 1, fun _ => by simp, fun i => by simp⟩

/-- UEB equivalence is symmetric. -/
@[category API, AMS 15 81]
theorem UEBEquiv.symm {d : ℕ} {ι κ : Type*}
    {U : ι → Matrix.unitaryGroup (Fin d) ℂ} {U' : κ → Matrix.unitaryGroup (Fin d) ℂ}
    (h : UEBEquiv U U') : UEBEquiv U' U := by
  rcases h with ⟨A, B, e, c, hc, hU⟩
  refine ⟨A⁻¹, B⁻¹, e.symm, fun j => (c (e.symm j))⁻¹, fun j => by simp [hc], fun j => ?_⟩
  have h1 := hU (e.symm j)
  rw [Equiv.apply_symm_apply] at h1
  have hne : c (e.symm j) ≠ 0 := by
    intro hz
    have := hc (e.symm j)
    simp [hz] at this
  have hA : (A⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 * (A : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self A
  have hB : (B : Matrix (Fin d) (Fin d) ℂ) * (B⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 = 1 := by
    simp
  calc
    (U (e.symm j) : Matrix (Fin d) (Fin d) ℂ)
        = (c (e.symm j))⁻¹ • (c (e.symm j) • (U (e.symm j) : Matrix (Fin d) (Fin d) ℂ)) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = (c (e.symm j))⁻¹ •
          ((A⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 *
            (c (e.symm j) • ((A : Matrix (Fin d) (Fin d) ℂ) *
              (U (e.symm j) : Matrix (Fin d) (Fin d) ℂ) *
              (B : Matrix (Fin d) (Fin d) ℂ))) *
            (B⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hA, Matrix.one_mul]
          simp only [Matrix.mul_assoc, hB, Matrix.mul_one]
    _ = (c (e.symm j))⁻¹ •
          ((A⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 * (U' j : Matrix (Fin d) (Fin d) ℂ) *
            (B⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1) := by
          rw [← h1]

/-- The permutation matrices `{latinSquarePermMatrix L j | j : Fin d}` associated with a Latin
square `L` form a Latin square of permutation matrices: every entry position `(r, k)` is hit
by exactly one `j`. -/
@[category test, AMS 5 15]
theorem latinSquarePermMatrix_unique {d : ℕ} (L : LatinSquare d) (r k : Fin d) :
    ∃! j : Fin d, latinSquarePermMatrix L j r k = 1 := by
  have hsurj : Function.Surjective (fun j : Fin d => L.mat j k) :=
    Finite.surjective_of_injective (L.col_injective k)
  obtain ⟨j, hj⟩ := hsurj r
  refine ⟨j, by simp [latinSquarePermMatrix_apply, hj], fun j' hj' => ?_⟩
  simp only [latinSquarePermMatrix_apply] at hj'
  split_ifs at hj' with h
  · exact L.col_injective k (h.symm.trans hj.symm)
  · norm_num at hj'

/-- Every shift-and-multiply basis is a unitary error basis (Werner [We01]). -/
@[category API, AMS 15 81]
theorem isUnitaryErrorBasis_shiftAndMultiplyBasis {d : ℕ} (L : LatinSquare d)
    (H : Fin d → Matrix (Fin d) (Fin d) ℂ) (hH : ∀ j, IsComplexHadamard (H j)) :
    IsUnitaryErrorBasis (shiftAndMultiplyBasis L H hH) := by
  refine ⟨by simp [Fintype.card_prod, sq], fun p q => ?_⟩
  rcases p with ⟨i, j⟩
  rcases q with ⟨i', j'⟩
  simp only [shiftAndMultiplyBasis, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, shiftAndMultiplyMatrix_apply]
  have hsum :
      (∑ k : Fin d, ∑ r : Fin d,
        star (if r = L.mat j k then H j i k else 0) *
          (if r = L.mat j' k then H j' i' k else 0)) =
      ∑ k : Fin d, if L.mat j k = L.mat j' k then star (H j i k) * H j' i' k else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (L.mat j k)
      (fun r _ hr => by simp [hr])
      (fun hmem => absurd (Finset.mem_univ _) hmem)]
    rw [show (if L.mat j k = L.mat j k then H j i k else 0) = H j i k from by
      split_ifs <;> first | rfl | contradiction]
    rw [mul_ite, mul_zero]
  rw [hsum]
  by_cases hj : j = j'
  · subst hj
    have hdiag : (∑ k : Fin d, if L.mat j k = L.mat j k then star (H j i k) * H j i' k else 0) =
        ∑ k : Fin d, star (H j i k) * H j i' k :=
      Finset.sum_congr rfl fun k _ => by split_ifs <;> first | rfl | contradiction
    rw [hdiag]
    simp only [Prod.mk.injEq, and_true]
    have hHrow : ∑ k : Fin d, star (H j i k) * H j i' k = (H j * (H j)ᴴ) i' i := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact mul_comm _ _
    rw [hHrow, (hH j).2, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hi : i = i'
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  · have hne : ∀ k : Fin d, L.mat j k ≠ L.mat j' k := fun k h => hj (L.col_injective k h)
    have hzero :
        (∑ k : Fin d, if L.mat j k = L.mat j' k then star (H j i k) * H j' i' k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [hne k]
    rw [hzero]
    simp [hj]

/-- Scaling a monomial matrix by a nonzero scalar preserves monomiality. -/
@[category API, AMS 15]
theorem IsMonomialMatrix.smul {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : IsMonomialMatrix M) {a : ℂ} (ha : a ≠ 0) :
    IsMonomialMatrix (a • M) := by
  rcases hM with ⟨σ, c, hc, hMeq⟩
  refine ⟨σ, fun i => a * c i, fun i => mul_ne_zero ha (hc i), fun i j => ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, hMeq i j]
  split_ifs <;> simp

/-- The conjugate transpose of a monomial matrix is monomial. -/
@[category API, AMS 15]
theorem IsMonomialMatrix.conjTranspose {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : IsMonomialMatrix M) :
    IsMonomialMatrix Mᴴ := by
  rcases hM with ⟨σ, c, hc, hMeq⟩
  refine ⟨σ.symm, fun j => star (c (σ.symm j)), fun j => star_ne_zero.mpr (hc (σ.symm j)),
    fun j i => ?_⟩
  simp only [Matrix.conjTranspose_apply, hMeq i j, Equiv.eq_symm_apply, eq_comm]
  split_ifs with h
  · subst h; simp
  · simp

/-- The product of two monomial matrices is monomial. -/
@[category API, AMS 15]
theorem IsMonomialMatrix.mul {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℂ}
    (hM : IsMonomialMatrix M) (hN : IsMonomialMatrix N) :
    IsMonomialMatrix (M * N) := by
  rcases hM with ⟨σ, c, hc, hMeq⟩
  rcases hN with ⟨τ, e, he, hNeq⟩
  refine ⟨τ * σ, fun i => c i * e (σ i), fun i => mul_ne_zero (hc i) (he (σ i)), fun i k => ?_⟩
  simp only [Matrix.mul_apply, hMeq i, hNeq]
  rw [Finset.sum_eq_single (σ i)
    (fun j _ hj => by simp [hj])
    (fun hmem => absurd (Finset.mem_univ _) hmem)]
  rw [show (if σ i = σ i then c i else 0) = c i from by
    split_ifs <;> first | rfl | contradiction]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by simpa [Equiv.Perm.mul_apply] using h1) h2
  · exact absurd (by simpa [Equiv.Perm.mul_apply] using h2) h1
  · simp

/-- Every matrix in a shift-and-multiply basis is monomial. -/
@[category API, AMS 15 81]
theorem isMonomialMatrix_shiftAndMultiplyMatrix {d : ℕ} (L : LatinSquare d)
    (H : Fin d → Matrix (Fin d) (Fin d) ℂ) (hH : ∀ j, IsComplexHadamard (H j))
    (i j : Fin d) :
    IsMonomialMatrix (shiftAndMultiplyMatrix L H i j) := by
  let σ := (latinSquareRowPerm L j).symm
  refine ⟨σ, fun r => H j i (σ r), fun r => ?_, fun r k => ?_⟩
  · intro hz
    have := (hH j).1 i (σ r)
    simp [hz] at this
  · have heq : r = L.mat j k ↔ k = σ r := by
      change r = latinSquareRowPerm L j k ↔ k = (latinSquareRowPerm L j).symm r
      rw [eq_comm, ← Equiv.eq_symm_apply]
    simp only [shiftAndMultiplyMatrix_apply, heq]
    split_ifs with h
    · simp [h]
    · rfl

/-- Every shift-and-multiply basis is monomial ([KR03]). -/
@[category API, AMS 15 81]
theorem isMonomialBasis_shiftAndMultiplyBasis {d : ℕ} (L : LatinSquare d)
    (H : Fin d → Matrix (Fin d) (Fin d) ℂ) (hH : ∀ j, IsComplexHadamard (H j)) :
    IsMonomialBasis (shiftAndMultiplyBasis L H hH) := by
  refine ⟨1, fun p => ?_⟩
  rw [OneMemClass.coe_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  exact isMonomialMatrix_shiftAndMultiplyMatrix L H hH p.1 p.2

/-- Any nice error basis that is UEB-equivalent to a shift-and-multiply basis is monomial
([KR03, Section V]). -/
@[category API, AMS 15 20 81]
theorem isMonomialBasis_of_isNiceErrorBasis_of_isShiftAndMultiplyBasis {d : ℕ} {G : Type}
    [Group G] [Fintype G] [DecidableEq G] {U : G → Matrix.unitaryGroup (Fin d) ℂ}
    (hNice : IsNiceErrorBasis U) (hSM : IsShiftAndMultiplyBasis U) :
    IsMonomialBasis U := by
  rcases hSM with ⟨L, H, hH, A, B, e, c, hc, hEq⟩
  refine ⟨A, fun g => ?_⟩
  have hc_ne : ∀ x, c x ≠ 0 := fun x hz => by
    have := hc x
    simp [hz] at this
  have hc1_conj : star (c 1) = (c 1)⁻¹ := by
    have hmul : star (c 1) * c 1 = 1 := by
      calc
        star (c 1) * c 1 = ((‖c 1‖ : ℂ) ^ (2 : ℕ)) := by simpa using (Complex.conj_mul' (c 1))
        _ = 1 := by simp [hc 1]
    exact eq_inv_of_mul_eq_one_left hmul
  have h1 : (shiftAndMultiplyBasis L H hH (e 1) : Matrix (Fin d) (Fin d) ℂ) =
      c 1 • ((A : Matrix (Fin d) (Fin d) ℂ) * (B : Matrix (Fin d) (Fin d) ℂ)) := by
    simpa [hNice.2.1] using hEq 1
  have h1_star : ((shiftAndMultiplyBasis L H hH (e 1) : Matrix (Fin d) (Fin d) ℂ))ᴴ =
      (c 1)⁻¹ • ((B : Matrix (Fin d) (Fin d) ℂ)ᴴ * (A : Matrix (Fin d) (Fin d) ℂ)ᴴ) := by
    rw [h1, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hc1_conj]
  have hB : (B : Matrix (Fin d) (Fin d) ℂ) * (B : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp B.2
  have hprod :
      ((A : Matrix (Fin d) (Fin d) ℂ) * (U g : Matrix (Fin d) (Fin d) ℂ) *
          (A : Matrix (Fin d) (Fin d) ℂ)ᴴ) =
        ((c g)⁻¹ * c 1) •
          ((shiftAndMultiplyBasis L H hH (e g) : Matrix (Fin d) (Fin d) ℂ) *
            ((shiftAndMultiplyBasis L H hH (e 1) : Matrix (Fin d) (Fin d) ℂ))ᴴ) := by
    rw [hEq g, h1_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    have hcoeff : ((c g)⁻¹ * c 1) * (c g * (c 1)⁻¹) = 1 := by
      field_simp [hc_ne g, hc_ne 1]
    rw [show (c g)⁻¹ * c 1 * c g * (c 1)⁻¹ = ((c g)⁻¹ * c 1) * (c g * (c 1)⁻¹) by ring, hcoeff,
      one_smul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (B : Matrix (Fin d) (Fin d) ℂ)
      (B : Matrix (Fin d) (Fin d) ℂ)ᴴ, hB, Matrix.one_mul]
  rw [hprod]
  refine IsMonomialMatrix.smul
    (IsMonomialMatrix.mul
      (isMonomialMatrix_shiftAndMultiplyMatrix L H hH (e g).1 (e g).2)
      (IsMonomialMatrix.conjTranspose
        (isMonomialMatrix_shiftAndMultiplyMatrix L H hH (e 1).1 (e 1).2)))
    (mul_ne_zero (inv_ne_zero (hc_ne g)) (hc_ne 1))

/-- The identity matrix is monomial. -/
@[category test, AMS 15]
theorem isMonomialMatrix_one (d : ℕ) :
    IsMonomialMatrix (1 : Matrix (Fin d) (Fin d) ℂ) := by
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_ne_zero, fun i j => ?_⟩
  simp [Matrix.one_apply, eq_comm]

/-- The $1 \times 1$ identity matrix is a complex Hadamard matrix. -/
@[category test, AMS 15]
theorem isComplexHadamard_one :
    IsComplexHadamard (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  refine ⟨fun i j => by simp [Matrix.one_apply, Fin.eq_zero i, Fin.eq_zero j], by simp⟩

/-- The $2 \times 2$ Walsh–Hadamard matrix is a complex Hadamard matrix. -/
@[category test, AMS 15]
theorem isComplexHadamard_hadamard2 :
    IsComplexHadamard !![(1 : ℂ), 1; 1, -1] := by
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> norm_num

/-- In dimension $d = 1$, the trivial group yields a nice error basis which is both
shift-and-multiply and monomial. -/
@[category test, AMS 20 81]
theorem exists_monomial_nice_error_basis_one :
    ∃ U : PUnit → Matrix.unitaryGroup (Fin 1) ℂ,
      IsNiceErrorBasis U ∧ IsMonomialBasis U := by
  refine ⟨fun _ => 1, ⟨⟨by simp, fun i j => ?_⟩, rfl, fun g h => ⟨1, by simp⟩⟩,
    ⟨1, fun _ => by simpa using isMonomialMatrix_one 1⟩⟩
  have hij : i = j := Subsingleton.elim i j
  simp [hij]

/-- In dimension $d = 1$, the trivial group yields a nice error basis of shift-and-multiply type. -/
@[category test, AMS 20 81]
theorem exists_shiftAndMultiply_nice_error_basis_one :
    ∃ U : PUnit → Matrix.unitaryGroup (Fin 1) ℂ,
      IsNiceErrorBasis U ∧ IsShiftAndMultiplyBasis U := by
  let L : LatinSquare 1 :=
    ⟨fun _ _ => 0, fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩
  let H : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ => 1
  have hH : ∀ j, IsComplexHadamard (H j) := fun _ => isComplexHadamard_one
  let e : PUnit ≃ Fin 1 × Fin 1 :=
    ⟨fun _ => (0, 0), fun _ => PUnit.unit, fun _ => rfl, fun p => by
      rcases p with ⟨i, j⟩
      ext <;> simp [Fin.eq_zero]⟩
  refine ⟨fun _ => 1, ⟨⟨by simp, fun i j => ?_⟩, rfl, fun g h => ⟨1, by simp⟩⟩,
    L, H, hH, 1, 1, e, fun _ => 1, fun _ => by simp, fun i => ?_⟩
  · have hij : i = j := Subsingleton.elim i j
    simp [hij]
  · ext r k
    simp [shiftAndMultiplyBasis, shiftAndMultiplyMatrix_apply, L, H, e, Fin.eq_zero r,
      Fin.eq_zero k]

/--
**Open Quantum Problem 6 (Schlingemann–Werner; solved negatively by Klappenecker–Rötteler [KR03]).**
Is every nice error basis equivalent (as a unitary error basis) to a shift-and-multiply basis?

No. Klappenecker and Rötteler [KR03] constructed nice error bases that are not UEB-equivalent to
any shift-and-multiply basis.
-/
@[category research solved, question, AMS 20 81 94]
theorem is_every_nice_error_basis_shift_and_multiply :
    ¬ ∀ (d : ℕ), 0 < d →
      ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
        (U : G → Matrix.unitaryGroup (Fin d) ℂ),
        IsNiceErrorBasis U → IsShiftAndMultiplyBasis U := by
  sorry

/--
**Klappenecker–Rötteler non-monomiality theorem ([KR03]).**
There exist a positive dimension $d$, a finite index group $G$ of order $d^2$, and a nice error
basis $U : G \to U(d)$ that is not simultaneously unitarily conjugable to monomial matrices.
Because any nice error basis equivalent to a shift-and-multiply basis is monomial, this gives a
strictly stronger result than the negative answer to `is_every_nice_error_basis_shift_and_multiply`.
-/
@[category research solved, AMS 20 81 94]
theorem exists_non_monomial_nice_error_basis :
    ∃ (d : ℕ) (_ : 0 < d) (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G)
      (U : G → Matrix.unitaryGroup (Fin d) ℂ),
      IsNiceErrorBasis U ∧ ¬ IsMonomialBasis U := by
  sorry

end OpenQuantumProblem6
