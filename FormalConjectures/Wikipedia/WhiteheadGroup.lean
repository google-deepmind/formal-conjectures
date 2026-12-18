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
# Vanishing of the Whitehead group for torsion-free groups

For a group $G$, Whitehead [Wh50] defined the *Whitehead group*
$\operatorname{Wh}(G) = K_1(\mathbb{Z}[G]) / \{\pm g : g \in G\}$ by dividing the stabilized
general linear group $\operatorname{GL}(\mathbb{Z}[G])$ by elementary transvection matrices and
trivial units $\pm g$ ($g \in G$); see also Milnor's survey [Mi66].

Bass, Heller, and Swan [BHS64] proved $\operatorname{Wh}(\mathbb{Z}^d) = 0$ for finitely generated
free abelian groups, while for a finite cyclic group $C_n$ ($n \ge 1$) combining Higman's unit
theorem [Hi40] with $SK_1(\mathbb{Z}[C_n]) = 0$ [BMS67] gives $\operatorname{Wh}(C_n) = 0$
precisely when $n \in \{1, 2, 3, 4, 6\}$ (see [Co73, §11]). It is conjectured that
$\operatorname{Wh}(G) = 0$ for every torsion-free group $G$.

*References:*
- [Wikipedia: Whitehead torsion](https://en.wikipedia.org/wiki/Whitehead_torsion)
- [Hi40] G. Higman, *The units of group-rings*, Proc. London Math. Soc. (2) **46** (1940),
  231–248, https://doi.org/10.1112/plms/s2-46.1.231.
- [Wh50] J. H. C. Whitehead, *Simple homotopy types*, Amer. J. Math. **72** (1950), no. 1, 1–57,
  https://doi.org/10.2307/2372133.
- [BHS64] H. Bass, A. Heller, R. G. Swan, *The Whitehead group of a polynomial extension*, Publ.
  Math. Inst. Hautes Études Sci. **22** (1964), 61–79, https://doi.org/10.1007/BF02684690.
- [Mi66] J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. **72** (1966), no. 3, 358–426,
  https://doi.org/10.1090/S0002-9904-1966-11484-2.
- [BMS67] H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for
  $\operatorname{SL}_n$ ($n \ge 3$) and $\operatorname{Sp}_{2n}$ ($n \ge 2$)*, Publ. Math. Inst.
  Hautes Études Sci. **33** (1967), 59–137, https://doi.org/10.1007/BF02684586.
- [Co73] M. M. Cohen, *A Course in Simple-Homotopy Theory*, Graduate Texts in Mathematics **10**,
  Springer, 1973.
-/

@[expose] public section

namespace WhiteheadGroup

/-- Block-pads an $n \times n$ matrix into an $(n + k) \times (n + k)$ matrix by placing `A` in the
top-left block and `1` along the remaining `k` diagonal entries. -/
def stabilizeMatrix {R : Type*} [Semiring R] {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + k)) (Fin (n + k)) R :=
  Matrix.of fun i j =>
    Fin.addCases
      (fun i₁ => Fin.addCases (fun j₁ => A i₁ j₁) (fun _ => 0) j)
      (fun i₂ => Fin.addCases (fun _ => 0) (fun j₂ => if i₂ = j₂ then 1 else 0) j)
      i

/-- Stabilization preserves the identity matrix. -/
@[category API, AMS 19 20]
theorem stabilizeMatrix_one {R : Type*} [Semiring R] (n k : ℕ) :
    stabilizeMatrix k (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
  · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp [stabilizeMatrix, Matrix.one_apply]
    · simp [stabilizeMatrix, Matrix.one_apply, Fin.addCases]
      intro h
      exact absurd (congrArg Fin.val h) (by simp; omega)
  · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp [stabilizeMatrix, Matrix.one_apply, Fin.addCases]
      intro h
      exact absurd (congrArg Fin.val h) (by simp; omega)
    · simp [stabilizeMatrix, Matrix.one_apply]

/-- Stabilization commutes with matrix multiplication. -/
@[category API, AMS 19 20]
theorem stabilizeMatrix_mul {R : Type*} [Semiring R] {n : ℕ} (k : ℕ)
    (A B : Matrix (Fin n) (Fin n) R) :
    stabilizeMatrix k A * stabilizeMatrix k B = stabilizeMatrix k (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_add]
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
    simp [stabilizeMatrix, Matrix.mul_apply]

/-- Stabilization homomorphism $\operatorname{GL}_n(R) \to \operatorname{GL}_{n + k}(R)$. -/
def stabilizeGL {R : Type*} [Semiring R] {n : ℕ} (k : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin (n + k)) R where
  toFun u :=
    { val := stabilizeMatrix k u.val
      inv := stabilizeMatrix k u.inv
      val_inv := by rw [stabilizeMatrix_mul, u.val_inv, stabilizeMatrix_one]
      inv_val := by rw [stabilizeMatrix_mul, u.inv_val, stabilizeMatrix_one] }
  map_one' := Units.ext (stabilizeMatrix_one n k)
  map_mul' u v := Units.ext (stabilizeMatrix_mul k u.val v.val).symm

/-- Generating set of trivial Whitehead elements in $\operatorname{GL}_N(\mathbb{Z}[G])$:
off-diagonal elementary transvections $I_N + r E_{i,j}$ ($i \ne j$) together with the stabilized
trivial units $\operatorname{diag}(\pm g, 1, \dots, 1)$ ($g \in G$). -/
def whiteheadTrivialGenerators (G : Type*) [Group G] (N : ℕ) :
    Set (Matrix.GeneralLinearGroup (Fin N) (MonoidAlgebra ℤ G)) :=
  {u | ∃ (i j : Fin N) (r : MonoidAlgebra ℤ G),
      i ≠ j ∧ u.val = 1 + Matrix.single i j r} ∪
  {u | ∃ (hN : 0 < N) (g : G) (ε : ℤ),
      (ε = 1 ∨ ε = -1) ∧
      u.val = Matrix.diagonal (fun i : Fin N =>
        if i = ⟨0, hN⟩ then MonoidAlgebra.single g ε else 1)}

/-- The Whitehead group $\operatorname{Wh}(G)$ vanishes if every
$u \in \operatorname{GL}_n(\mathbb{Z}[G])$ stabilizes for some $k \ge 0$ into the subgroup
generated by `whiteheadTrivialGenerators G (n + k)`. -/
def HasTrivialWhiteheadGroup (G : Type*) [Group G] : Prop :=
  ∀ (n : ℕ) (u : Matrix.GeneralLinearGroup (Fin n) (MonoidAlgebra ℤ G)),
    ∃ k : ℕ, stabilizeGL k u ∈ Subgroup.closure (whiteheadTrivialGenerators G (n + k))

/-- The $1 \times 1$ identity matrix belongs to `whiteheadTrivialGenerators G 1`. -/
@[category test, AMS 19 20]
theorem one_mem_whiteheadTrivialGenerators (G : Type*) [Group G] :
    (1 : Matrix.GeneralLinearGroup (Fin 1) (MonoidAlgebra ℤ G)) ∈
      whiteheadTrivialGenerators G 1 := by
  refine Or.inr ⟨Nat.zero_lt_one, 1, 1, Or.inl rfl, ?_⟩
  ext i j
  fin_cases i
  fin_cases j
  simp [MonoidAlgebra.one_def]

/-- Every off-diagonal $2 \times 2$ transvection `1 + Matrix.single 0 1 r` belongs to
`whiteheadTrivialGenerators G 2`. -/
@[category test, AMS 19 20]
theorem transvection_mem_whiteheadTrivialGenerators (G : Type*) [Group G]
    (r : MonoidAlgebra ℤ G)
    (u : Matrix.GeneralLinearGroup (Fin 2) (MonoidAlgebra ℤ G))
    (hu : u.val = 1 + Matrix.single (0 : Fin 2) 1 r) :
    u ∈ whiteheadTrivialGenerators G 2 :=
  Or.inl ⟨0, 1, r, by decide, hu⟩

/-! ### Proof of the trivial group case

Over `ℤ`, every invertible matrix is a product of elementary transvections and the sign matrix
$\operatorname{diag}(\pm 1, 1, \dots, 1)$. We prove this by clearing one column at a time with the
Euclidean algorithm, and then transport the result to `MonoidAlgebra ℤ G` for a trivial group `G`.
-/

/-- Elementary transvections and the sign matrix $\operatorname{diag}(\pm 1, 1, \dots, 1)$ in
$M_N(\mathbb{Z})$. -/
def intElementaryGenerators (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℤ) :=
  {A | ∃ (i j : Fin N) (c : ℤ), i ≠ j ∧ A = Matrix.transvection i j c} ∪
  {A | ∃ (hN : 0 < N) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      A = Matrix.diagonal fun i : Fin N => if i = ⟨0, hN⟩ then ε else 1}

/-- Matrices whose columns with index at least `m` agree with those of the identity matrix. -/
def ColumnsOneFrom {N : ℕ} (m : ℕ) (M : Matrix (Fin N) (Fin N) ℤ) : Prop :=
  ∀ i j : Fin N, m ≤ (j : ℕ) → M i j = (1 : Matrix (Fin N) (Fin N) ℤ) i j

/-- Products of elementary generators have unit determinant. -/
@[category API, AMS 19 20]
theorem isUnit_det_of_mem_closure_intElementaryGenerators {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℤ} (hA : A ∈ Submonoid.closure (intElementaryGenerators N)) :
    IsUnit A.det := by
  induction hA using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, j, c, hij, rfl⟩ | ⟨hN, ε, hε, rfl⟩
    · simp [Matrix.det_transvection_of_ne _ _ hij]
    · rcases hε with rfl | rfl <;> simp [Matrix.det_diagonal, Finset.prod_ite_eq', Int.isUnit_iff]
  | one => simp
  | mul x y _ _ hx hy => rw [Matrix.det_mul]; exact hx.mul hy

/-- Products of elementary generators have a left inverse of the same form. -/
@[category API, AMS 19 20]
theorem exists_mul_eq_one_of_mem_closure_intElementaryGenerators {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℤ} (hA : A ∈ Submonoid.closure (intElementaryGenerators N)) :
    ∃ B ∈ Submonoid.closure (intElementaryGenerators N), B * A = 1 := by
  induction hA using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, j, c, hij, rfl⟩ | ⟨hN, ε, hε, rfl⟩
    · refine ⟨Matrix.transvection i j (-c), Submonoid.subset_closure
        (Or.inl ⟨i, j, -c, hij, rfl⟩), ?_⟩
      rw [Matrix.transvection_mul_transvection_same _ _ hij, neg_add_cancel,
        Matrix.transvection_zero]
    · refine ⟨_, Submonoid.subset_closure (Or.inr ⟨hN, ε, hε, rfl⟩), ?_⟩
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      split_ifs <;> rcases hε with rfl | rfl <;> norm_num
  | one => exact ⟨1, Submonoid.one_mem _, mul_one 1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨Bx, hBx, hBxx⟩ := hx
    obtain ⟨By, hBy, hByy⟩ := hy
    refine ⟨By * Bx, Submonoid.mul_mem _ hBy hBx, ?_⟩
    calc By * Bx * (x * y) = By * (Bx * x * y) := by simp only [mul_assoc]
      _ = 1 := by rw [hBxx, one_mul, hByy]

/-- Cancel a product of elementary generators on the left. -/
@[category API, AMS 19 20]
theorem mem_closure_intElementaryGenerators_of_mul_mem {N : ℕ}
    {A M : Matrix (Fin N) (Fin N) ℤ} (hA : A ∈ Submonoid.closure (intElementaryGenerators N))
    (hAM : A * M ∈ Submonoid.closure (intElementaryGenerators N)) :
    M ∈ Submonoid.closure (intElementaryGenerators N) := by
  obtain ⟨B, hB, hBA⟩ := exists_mul_eq_one_of_mem_closure_intElementaryGenerators hA
  have hM : M = B * (A * M) := by rw [← mul_assoc, hBA, one_mul]
  rw [hM]
  exact Submonoid.mul_mem _ hB hAM

/-- Left multiplication by a matrix whose columns from `m` on are those of the identity preserves
this property. -/
@[category API, AMS 19 20]
theorem ColumnsOneFrom.mul {N m : ℕ} {A M : Matrix (Fin N) (Fin N) ℤ}
    (hA : ColumnsOneFrom m A) (hM : ColumnsOneFrom m M) : ColumnsOneFrom m (A * M) := by
  intro i j hj
  have h : ∀ k, M k j = (1 : Matrix (Fin N) (Fin N) ℤ) k j := fun k => hM k j hj
  calc (A * M) i j = (A * 1) i j := by simp only [Matrix.mul_apply, h]
    _ = _ := by rw [Matrix.mul_one, hA i j hj]

/-- A transvection that adds a multiple of row `b < m` fixes the columns from `m` on. -/
@[category API, AMS 19 20]
theorem columnsOneFrom_transvection {N m : ℕ} (a b : Fin N) (hb : (b : ℕ) < m) (c : ℤ) :
    ColumnsOneFrom m (Matrix.transvection a b c) := by
  intro i j hj
  have hbj : b ≠ j := fun h => by rw [h] at hb; omega
  simp [Matrix.transvection, Matrix.single_apply, hbj]

/-- Euclidean step: row operations among the first `m + 1` rows produce an entry `± 1` in
column `m` within these rows. -/
@[category API, AMS 19 20]
theorem exists_natAbs_eq_one {N m : ℕ} (hm : m < N) :
    ∀ (k : ℕ) (M : Matrix (Fin N) (Fin N) ℤ),
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) ≤ m), (M i ⟨m, hm⟩).natAbs = k →
      ColumnsOneFrom (m + 1) M → IsUnit M.det →
      ∃ A ∈ Submonoid.closure (intElementaryGenerators N),
        ColumnsOneFrom (m + 1) (A * M) ∧ IsUnit (A * M).det ∧
        ∃ r : Fin N, (r : ℕ) ≤ m ∧ ((A * M) r ⟨m, hm⟩).natAbs = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro M hk hM hdet
  set p : Fin N := ⟨m, hm⟩ with hp
  set S := Finset.univ.filter (fun i : Fin N => (i : ℕ) ≤ m) with hS
  -- The row `p` of `M⁻¹` vanishes outside `S`.
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hInv : ∀ j : Fin N, m < (j : ℕ) → M⁻¹ p j = 0 := by
    intro j hj
    have h' : ∀ k, M k j = (1 : Matrix (Fin N) (Fin N) ℤ) k j := fun k => hM k j hj
    have h1 : (M⁻¹ * M) p j = (M⁻¹ * 1) p j := by simp only [Matrix.mul_apply, h']
    have hpj : p ≠ j := by
      intro h
      rw [← h] at hj
      exact lt_irrefl _ hj
    rw [hNM, Matrix.mul_one, Matrix.one_apply_ne hpj] at h1
    exact h1.symm
  have hsum : ∑ i ∈ S, M⁻¹ p i * M i p = 1 := by
    have h1 : (M⁻¹ * M) p p = 1 := by rw [hNM, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin N => (i : ℕ) ≤ m)] at h1
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (i : ℕ) ≤ m), M⁻¹ p i * M i p = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      rw [hInv i hi, zero_mul]
    rw [h0, add_zero] at h1
    exact h1
  by_cases h2 : ∃ a b : Fin N, (a : ℕ) ≤ m ∧ (b : ℕ) ≤ m ∧ a ≠ b ∧ M a p ≠ 0 ∧
      (M a p).natAbs ≤ (M b p).natAbs
  · -- Reduce the entry in row `b` modulo the entry in row `a`.
    obtain ⟨a, b, ha, hb, hab, ha0, hle⟩ := h2
    set A₁ := Matrix.transvection b a (-(M b p / M a p)) with hA₁
    have hA₁mem : A₁ ∈ Submonoid.closure (intElementaryGenerators N) :=
      Submonoid.subset_closure (Or.inl ⟨b, a, _, hab.symm, rfl⟩)
    have hcol : ColumnsOneFrom (m + 1) (A₁ * M) :=
      (columnsOneFrom_transvection b a (by omega) _).mul hM
    have hdet₁ : IsUnit (A₁ * M).det := by
      rw [Matrix.det_mul, hA₁, Matrix.det_transvection_of_ne _ _ hab.symm, one_mul]
      exact hdet
    have hbp : (A₁ * M) b p = M b p % M a p := by
      rw [hA₁, Matrix.transvection_mul_apply_same, Int.emod_def]
      ring
    have hlt : ((A₁ * M) b p).natAbs < (M b p).natAbs := by
      rw [hbp]
      have h0 : 0 ≤ M b p % M a p := Int.emod_nonneg _ ha0
      have h1 : M b p % M a p < |M a p| := Int.emod_lt_abs _ ha0
      have h3 := Int.natAbs_lt_natAbs_of_nonneg_of_lt h0 h1
      rw [Int.natAbs_abs] at h3
      exact lt_of_lt_of_le h3 hle
    have hlt' : ∑ i ∈ S, ((A₁ * M) i p).natAbs < k := by
      rw [← hk]
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨b, by simp [hS, hb], hlt⟩
      by_cases hib : i = b
      · rw [hib]; exact hlt.le
      · rw [hA₁, Matrix.transvection_mul_apply_of_ne _ _ _ _ hib]
    obtain ⟨A₂, hA₂, hcol₂, hdet₂, r, hr, hr1⟩ := ih _ hlt' (A₁ * M) rfl hcol hdet₁
    refine ⟨A₂ * A₁, Submonoid.mul_mem _ hA₂ hA₁mem, ?_, ?_, r, hr, ?_⟩ <;>
      rw [mul_assoc] <;> assumption
  · -- At most one entry of column `p` within `S` is nonzero.
    push_neg at h2
    by_cases h1 : ∃ a : Fin N, (a : ℕ) ≤ m ∧ M a p ≠ 0
    · obtain ⟨a, ha, ha0⟩ := h1
      have hzero : ∀ b : Fin N, (b : ℕ) ≤ m → b ≠ a → M b p = 0 := by
        intro b hb hba
        by_contra hb0
        rcases le_total (M a p).natAbs (M b p).natAbs with h | h
        · exact absurd h (not_le.mpr (h2 a b ha hb (Ne.symm hba) ha0))
        · exact absurd h (not_le.mpr (h2 b a hb ha hba hb0))
      have hone : M⁻¹ p a * M a p = 1 := by
        refine Eq.trans (Finset.sum_eq_single a (fun b hb hba => ?_) fun haS => ?_).symm hsum
        · simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          rw [hzero b hb hba, mul_zero]
        · exact absurd (by simp [hS, ha] : a ∈ S) haS
      refine ⟨1, Submonoid.one_mem _, by rwa [one_mul], by rwa [one_mul], a, ha, ?_⟩
      rw [one_mul]
      exact Int.isUnit_iff_natAbs_eq.mp (isUnit_of_mul_eq_one_right _ _ hone)
    · push_neg at h1
      exfalso
      have : ∑ i ∈ S, M⁻¹ p i * M i p = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [h1 i hi, mul_zero]
      rw [hsum] at this
      exact one_ne_zero this

/-- Pivot step when the unit entry lies in another row. -/
@[category API, AMS 19 20]
theorem exists_pivot_eq_one_of_ne {N m : ℕ} (hm : m < N) (M : Matrix (Fin N) (Fin N) ℤ)
    (hM : ColumnsOneFrom (m + 1) M) (hdet : IsUnit M.det) (r : Fin N) (hr : (r : ℕ) ≤ m)
    (hrp : r ≠ ⟨m, hm⟩) (hr1 : (M r ⟨m, hm⟩).natAbs = 1) :
    ∃ A ∈ Submonoid.closure (intElementaryGenerators N),
      ColumnsOneFrom (m + 1) (A * M) ∧ IsUnit (A * M).det ∧ (A * M) ⟨m, hm⟩ ⟨m, hm⟩ = 1 := by
  set p : Fin N := ⟨m, hm⟩ with hp
  have hsq : M r p * M r p = 1 := by
    rcases Int.natAbs_eq (M r p) with h | h <;> rw [h, hr1] <;> norm_num
  refine ⟨Matrix.transvection p r ((1 - M p p) * M r p),
    Submonoid.subset_closure (Or.inl ⟨p, r, _, hrp.symm, rfl⟩),
    (columnsOneFrom_transvection p r (by omega) _).mul hM, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_transvection_of_ne _ _ hrp.symm, one_mul]
    exact hdet
  · rw [Matrix.transvection_mul_apply_same]
    linear_combination (1 - M p p) * hsq

/-- Pivot step: make the diagonal entry of column `m` equal to `1`. -/
@[category API, AMS 19 20]
theorem exists_pivot_eq_one {N m : ℕ} (hm : m < N) (M : Matrix (Fin N) (Fin N) ℤ)
    (hM : ColumnsOneFrom (m + 1) M) (hdet : IsUnit M.det) (r : Fin N) (hr : (r : ℕ) ≤ m)
    (hr1 : (M r ⟨m, hm⟩).natAbs = 1) :
    ∃ A ∈ Submonoid.closure (intElementaryGenerators N),
      ColumnsOneFrom (m + 1) (A * M) ∧ IsUnit (A * M).det ∧ (A * M) ⟨m, hm⟩ ⟨m, hm⟩ = 1 := by
  set p : Fin N := ⟨m, hm⟩ with hp
  by_cases hrp : r = p
  swap
  · exact exists_pivot_eq_one_of_ne hm M hM hdet r hr hrp hr1
  subst hrp
  rcases Int.natAbs_eq (M p p) with h | h <;> rw [hr1] at h
  · exact ⟨1, Submonoid.one_mem _, by rwa [one_mul], by rwa [one_mul], by
      rw [one_mul]; simpa using h⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · -- Negate row `0` with the sign matrix.
    subst hm0
    set D : Matrix (Fin N) (Fin N) ℤ :=
      Matrix.diagonal fun i : Fin N => if i = ⟨0, hm⟩ then -1 else 1 with hD
    have hDmem : D ∈ Submonoid.closure (intElementaryGenerators N) :=
      Submonoid.subset_closure (Or.inr ⟨hm, -1, Or.inr rfl, rfl⟩)
    refine ⟨D, hDmem, ?_, ?_, ?_⟩
    · refine ColumnsOneFrom.mul (fun i j hj => ?_) hM
      have hj0 : j ≠ ⟨0, hm⟩ := fun h => by rw [h] at hj; simp at hj
      by_cases hij : i = j
      · subst hij; simp [hD, hj0]
      · simp [hD, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    · rw [Matrix.det_mul]
      exact (isUnit_det_of_mem_closure_intElementaryGenerators hDmem).mul hdet
    · rw [hD, Matrix.diagonal_mul, if_pos rfl, h]
      norm_num
  · -- Use row `0` to move a `1` into column `p`, then pivot from row `0`.
    set q : Fin N := ⟨0, by omega⟩ with hq
    have hqp : q ≠ p := by
      intro h
      have := congrArg Fin.val h
      change 0 = m at this
      omega
    set A₁ := Matrix.transvection q p (M q p - 1) with hA₁
    have hA₁mem : A₁ ∈ Submonoid.closure (intElementaryGenerators N) :=
      Submonoid.subset_closure (Or.inl ⟨q, p, _, hqp, rfl⟩)
    have hcol : ColumnsOneFrom (m + 1) (A₁ * M) :=
      (columnsOneFrom_transvection q p (by change m < m + 1; omega) _).mul hM
    have hdet₁ : IsUnit (A₁ * M).det := by
      rw [Matrix.det_mul, hA₁, Matrix.det_transvection_of_ne _ _ hqp, one_mul]
      exact hdet
    have hq1 : ((A₁ * M) q p).natAbs = 1 := by
      have : (A₁ * M) q p = 1 := by
        rw [hA₁, Matrix.transvection_mul_apply_same, h]
        push_cast
        ring
      rw [this]
      rfl
    obtain ⟨A₂, hA₂, hcol₂, hdet₂, hpp⟩ :=
      exists_pivot_eq_one_of_ne hm (A₁ * M) hcol hdet₁ q (by change 0 ≤ m; omega) hqp hq1
    refine ⟨A₂ * A₁, Submonoid.mul_mem _ hA₂ hA₁mem, ?_, ?_, ?_⟩ <;>
      rw [mul_assoc] <;> assumption

/-- Adding multiples of row `p` to several other rows is a product of transvections. -/
@[category API, AMS 19 20]
theorem one_add_sum_single_mem_closure {N : ℕ} (p : Fin N) (c : Fin N → ℤ) :
    ∀ s : Finset (Fin N), p ∉ s →
      1 + ∑ i ∈ s, Matrix.single i p (c i) ∈ Submonoid.closure (intElementaryGenerators N) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.sum_empty, add_zero]
    exact Submonoid.one_mem _
  | insert a s ha ih =>
    intro hp
    have hpa : a ≠ p := fun h => hp (by rw [← h]; exact Finset.mem_insert_self a s)
    have hps : p ∉ s := fun h => hp (Finset.mem_insert_of_mem h)
    have heq : 1 + ∑ i ∈ insert a s, Matrix.single i p (c i) =
        Matrix.transvection a p (c a) * (1 + ∑ i ∈ s, Matrix.single i p (c i)) := by
      have hz : Matrix.single a p (c a) * ∑ i ∈ s, Matrix.single i p (c i) = 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        exact Matrix.single_mul_single_of_ne _ _ _ _ (fun h => hps (by rw [h]; exact hi)) _
      rw [Finset.sum_insert ha, Matrix.transvection, add_mul, one_mul, mul_add, mul_one, hz,
        add_zero]
      abel
    rw [heq]
    exact Submonoid.mul_mem _ (Submonoid.subset_closure (Or.inl ⟨a, p, _, hpa, rfl⟩)) (ih hps)

/-- Clearing step: once the pivot is `1`, clear the rest of column `m`. -/
@[category API, AMS 19 20]
theorem exists_columnsOneFrom {N m : ℕ} (hm : m < N) (M : Matrix (Fin N) (Fin N) ℤ)
    (hM : ColumnsOneFrom (m + 1) M) (hdet : IsUnit M.det) (hpp : M ⟨m, hm⟩ ⟨m, hm⟩ = 1) :
    ∃ A ∈ Submonoid.closure (intElementaryGenerators N),
      ColumnsOneFrom m (A * M) ∧ IsUnit (A * M).det := by
  set p : Fin N := ⟨m, hm⟩ with hp
  set A := 1 + ∑ i ∈ Finset.univ.erase p, Matrix.single i p (-M i p) with hA
  have hAmem : A ∈ Submonoid.closure (intElementaryGenerators N) :=
    one_add_sum_single_mem_closure p (fun i => -M i p) _ (Finset.notMem_erase p _)
  refine ⟨A, hAmem, ?_, ?_⟩
  · intro i j hj
    rcases Nat.lt_or_ge m j with hlt | hle
    · refine ((fun i' j' hj' => ?_ : ColumnsOneFrom (m + 1) A).mul hM) i j hlt
      have hpj : p ≠ j' := by
        intro h
        rw [← h] at hj'
        change m + 1 ≤ m at hj'
        omega
      simp [hA, Matrix.sum_apply, Matrix.single_apply, hpj]
    · have hj' : j = p := Fin.ext (by change (j : ℕ) = m; omega)
      subst hj'
      have hcol : (A * M) i p =
          M i p + ∑ i' ∈ Finset.univ.erase p, (Matrix.single i' p (-M i' p) * M) i p := by
        rw [hA, add_mul, one_mul, Finset.sum_mul, Matrix.add_apply, Matrix.sum_apply]
      rw [hcol]
      by_cases hip : i = p
      · subst hip
        have h0 : ∑ i' ∈ Finset.univ.erase p, (Matrix.single i' p (-M i' p) * M) p p = 0 :=
          Finset.sum_eq_zero fun i' hi' =>
            Matrix.single_mul_apply_of_ne _ _ _ _ _ (Finset.ne_of_mem_erase hi').symm _
        rw [h0, hpp, add_zero, Matrix.one_apply_eq]
      · rw [Finset.sum_eq_single i]
        · rw [Matrix.single_mul_apply_same, hpp, Matrix.one_apply_ne hip]
          ring
        · intro b _ hbi
          exact Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm hbi) _
        · intro hi
          exact absurd (Finset.mem_erase.mpr ⟨hip, Finset.mem_univ i⟩) hi
  · rw [Matrix.det_mul]
    exact (isUnit_det_of_mem_closure_intElementaryGenerators hAmem).mul hdet

/-- Every invertible integer matrix is a product of elementary transvections and sign matrices. -/
@[category API, AMS 19 20]
theorem mem_closure_intElementaryGenerators {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ)
    (hdet : IsUnit M.det) : M ∈ Submonoid.closure (intElementaryGenerators N) := by
  suffices h : ∀ m ≤ N, ∀ M : Matrix (Fin N) (Fin N) ℤ, ColumnsOneFrom m M → IsUnit M.det →
      M ∈ Submonoid.closure (intElementaryGenerators N) from
    h N le_rfl M (fun i j hj => absurd j.isLt (not_lt.mpr hj)) hdet
  intro m
  induction m with
  | zero =>
    intro _ M hM _
    have : M = 1 := Matrix.ext fun i j => hM i j (Nat.zero_le _)
    rw [this]
    exact Submonoid.one_mem _
  | succ m ih =>
    intro hmN M hM hdet
    have hm : m < N := hmN
    obtain ⟨A₁, hA₁, hcol₁, hdet₁, r, hr, hr1⟩ :=
      exists_natAbs_eq_one hm _ M rfl hM hdet
    obtain ⟨A₂, hA₂, hcol₂, hdet₂, hpp⟩ :=
      exists_pivot_eq_one hm (A₁ * M) hcol₁ hdet₁ r hr hr1
    obtain ⟨A₃, hA₃, hcol₃, hdet₃⟩ := exists_columnsOneFrom hm (A₂ * (A₁ * M)) hcol₂ hdet₂ hpp
    have := ih hm.le _ hcol₃ hdet₃
    exact mem_closure_intElementaryGenerators_of_mul_mem hA₁
      (mem_closure_intElementaryGenerators_of_mul_mem hA₂
        (mem_closure_intElementaryGenerators_of_mul_mem hA₃ this))

/-- The augmentation map $\mathbb{Z}[G] \to \mathbb{Z}$. -/
noncomputable def augmentation (G : Type*) [Group G] : MonoidAlgebra ℤ G →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ G 1).toRingHom

/-- For a trivial group `G`, the augmentation is inverse to the cast `ℤ → ℤ[G]`. -/
@[category API, AMS 19 20]
theorem intCast_augmentation {G : Type*} [Group G] [Subsingleton G] (x : MonoidAlgebra ℤ G) :
    ((augmentation G x : ℤ) : MonoidAlgebra ℤ G) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Int.cast_add, hx, hy]
  | single g r =>
    rw [Subsingleton.elim g 1, MonoidAlgebra.intCast_def, Int.cast_id]
    simp [augmentation]

/-- A unit lies in the subgroup generated by a set of units if its matrix lies in the
submonoid generated by their matrices. -/
@[category API, AMS 19 20]
theorem mem_closure_of_val_mem_closure {G : Type*} [Group G] {N : ℕ}
    (u : Matrix.GeneralLinearGroup (Fin N) (MonoidAlgebra ℤ G))
    (h : u.val ∈ Submonoid.closure (Units.val '' whiteheadTrivialGenerators G N)) :
    u ∈ Subgroup.closure (whiteheadTrivialGenerators G N) := by
  have h' : u.val ∈ (Submonoid.closure (whiteheadTrivialGenerators G N)).map (Units.coeHom _) := by
    rw [MonoidHom.map_mclosure]
    simpa using h
  obtain ⟨v, hv, hvu⟩ := Submonoid.mem_map.mp h'
  have : v = u := Units.ext (by simpa using hvu)
  rw [← this]
  exact (Submonoid.closure_le.mpr fun x hx => Subgroup.subset_closure hx :
    Submonoid.closure _ ≤ (Subgroup.closure (whiteheadTrivialGenerators G N)).toSubmonoid) hv

/-- For a trivial group `G`, every element of $\operatorname{GL}_N(\mathbb{Z}[G])$ lies in the
subgroup generated by the trivial Whitehead elements. -/
@[category API, AMS 19 20]
theorem mem_closure_whiteheadTrivialGenerators_of_subsingleton (G : Type*) [Group G]
    [Subsingleton G] (N : ℕ) (u : Matrix.GeneralLinearGroup (Fin N) (MonoidAlgebra ℤ G)) :
    u ∈ Subgroup.closure (whiteheadTrivialGenerators G N) := by
  set ψ := Int.castRingHom (MonoidAlgebra ℤ G)
  set M : Matrix (Fin N) (Fin N) ℤ := (augmentation G).mapMatrix u.val with hM
  have hMinv : M * (augmentation G).mapMatrix (u⁻¹).val = 1 := by
    rw [hM, ← map_mul, Units.mul_inv, map_one]
  have hdet : IsUnit M.det :=
    isUnit_of_mul_eq_one _ _ (by rw [← Matrix.det_mul, hMinv, Matrix.det_one])
  have hu : u.val = ψ.mapMatrix M := by
    ext i j
    simp [hM, ψ, intCast_augmentation]
  apply mem_closure_of_val_mem_closure
  rw [hu]
  have hmem := Submonoid.mem_map_of_mem ψ.mapMatrix (mem_closure_intElementaryGenerators M hdet)
  rw [MonoidHom.map_mclosure] at hmem
  refine Submonoid.closure_mono ?_ hmem
  rintro X ⟨A, hA, rfl⟩
  rcases hA with ⟨i, j, c, hij, rfl⟩ | ⟨hN, ε, hε, rfl⟩
  · have hval : ψ.mapMatrix (Matrix.transvection i j c) =
        1 + Matrix.single i j (c : MonoidAlgebra ℤ G) := by
      rw [Matrix.transvection, map_add, map_one, RingHom.mapMatrix_apply, Matrix.map_single,
        eq_intCast]
    rw [hval]
    refine ⟨⟨1 + Matrix.single i j (c : MonoidAlgebra ℤ G),
      1 + Matrix.single i j (-(c : MonoidAlgebra ℤ G)), ?_, ?_⟩,
      Or.inl ⟨i, j, (c : MonoidAlgebra ℤ G), hij, rfl⟩, rfl⟩
    · simp [mul_add, add_mul, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, ← Matrix.single_neg]
    · simp [mul_add, add_mul, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, ← Matrix.single_neg]
  · set D : Matrix (Fin N) (Fin N) (MonoidAlgebra ℤ G) :=
      Matrix.diagonal fun i : Fin N => if i = ⟨0, hN⟩ then MonoidAlgebra.single 1 ε else 1
      with hD
    have hval : ψ.mapMatrix (Matrix.diagonal fun i : Fin N => if i = ⟨0, hN⟩ then ε else 1) =
        D := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [hD, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_eq]
        split_ifs
        · rw [eq_intCast, MonoidAlgebra.intCast_def, Int.cast_id]
        · exact map_one ψ
      · simp [hD, Matrix.diagonal_apply_ne _ hij]
    have hDD : D * D = 1 := by
      rw [hD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      split_ifs
      · rcases hε with rfl | rfl <;> simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
      · exact mul_one 1
    rw [hval]
    exact ⟨⟨D, D, hDD, hDD⟩, Or.inr ⟨hN, 1, ε, hε, rfl⟩, rfl⟩

/--
**Trivial group case**: $\operatorname{Wh}(G) = 0$ when $G$ is trivial, via Euclidean row and
column reduction over $\mathbb{Z}$.
-/
@[category textbook, AMS 19 20]
theorem hasTrivialWhiteheadGroup_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    HasTrivialWhiteheadGroup G :=
  fun _ _ => ⟨0, mem_closure_whiteheadTrivialGenerators_of_subsingleton G _ _⟩

/--
**Bass–Heller–Swan theorem** [BHS64]: the Whitehead group of every finitely generated free abelian
group $\mathbb{Z}^d$ vanishes.
-/
@[category research solved, AMS 19 20]
theorem bass_heller_swan_free_abelian (d : ℕ) :
    HasTrivialWhiteheadGroup (Multiplicative (Fin d → ℤ)) := by
  sorry

/--
**Finite cyclic groups** [Hi40, BMS67, Co73]: for $n \ge 1$, the cyclic group $C_n$ of order $n$
satisfies $\operatorname{Wh}(C_n) = 0$ precisely for $n \in \{1, 2, 3, 4, 6\}$, combining Higman's
characterization of trivial units in $\mathbb{Z}[C_n]$ [Hi40] with $SK_1(\mathbb{Z}[C_n]) = 0$
[BMS67] (see [Co73, §11]). The guard $1 \le n$ excludes `ZMod 0`, which is isomorphic to
$\mathbb{Z}$ rather than a finite cyclic group.
-/
@[category research solved, AMS 19 20]
theorem hasTrivialWhiteheadGroup_cyclic_iff {n : ℕ} (hn : 1 ≤ n) :
    HasTrivialWhiteheadGroup (Multiplicative (ZMod n)) ↔ n ∈ ({1, 2, 3, 4, 6} : Set ℕ) := by
  sorry

/--
**Whitehead group vanishing conjecture** [Mi66]: for every torsion-free group $G$, the Whitehead
group $\operatorname{Wh}(G)$ vanishes.
-/
@[category research open, AMS 19 20]
theorem whitehead_group_vanishing_conjecture (G : Type*) [Group G]
    (hG : Monoid.IsTorsionFree G) :
    HasTrivialWhiteheadGroup G := by
  sorry

end WhiteheadGroup
