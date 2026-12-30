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
/-
Copyright 2026 Chris Wiseman.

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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic
public import FormalConjecturesForMathlib.Combinatorics.BalisterGyoriSchelp.SubsetAlg

@[expose] public section

namespace BGS

/-- Skew-symmetric matrix predicate (with explicit zero diagonal). -/
def IsSkew {α R : Type*} [Ring R] (A : Matrix α α R) : Prop :=
  (∀ x y, A y x = - A x y) ∧ (∀ x, A x x = 0)

lemma fin_two_eq (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k
  · left; rfl
  · right; rfl

/-- The Pfaffian of a `(2m) × (2m)` matrix over a `ℚ`-algebra, indexed by `Fin m × Fin 2`. -/
def pfaffian {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ)
    (A : Matrix (Fin m × Fin 2) (Fin m × Fin 2) R) : R :=
  ((2 ^ m * m.factorial : ℚ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin m × Fin 2),
      (Equiv.Perm.sign σ : ℤ) • ∏ r : Fin m, A (σ (r, 0)) (σ (r, 1))

lemma pfaffian_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin 0 × Fin 2) (Fin 0 × Fin 2) R) :
    pfaffian 0 A = 1 := by
  simp [pfaffian]

lemma pfaffian_map {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →ₐ[ℚ] S) (m : ℕ) (A : Matrix (Fin m × Fin 2) (Fin m × Fin 2) R) :
    f (pfaffian m A) = pfaffian m (A.map f) := by
  simp only [pfaffian, map_smul, map_sum, map_zsmul, map_prod, Matrix.map_apply]

lemma pfaffian_submatrix_perm {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ)
    (A : Matrix (Fin m × Fin 2) (Fin m × Fin 2) R) (τ : Equiv.Perm (Fin m × Fin 2)) :
    pfaffian m (A.submatrix τ τ) = (Equiv.Perm.sign τ : ℤ) • pfaffian m A := by
  simp only [pfaffian, Matrix.submatrix_apply, Algebra.smul_def]
  rw [mul_left_comm]
  apply congr_arg (fun s : R => algebraMap ℚ R (2 ^ m * m.factorial : ℚ)⁻¹ * s)
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply, map_mul,
    Units.val_mul]
  have hsq : algebraMap ℤ R (Equiv.Perm.sign τ : ℤ) * algebraMap ℤ R (Equiv.Perm.sign τ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  calc algebraMap ℤ R (Equiv.Perm.sign σ : ℤ) * ∏ r : Fin m, A (τ (σ (r, 0))) (τ (σ (r, 1)))
      = (algebraMap ℤ R (Equiv.Perm.sign τ : ℤ) * algebraMap ℤ R (Equiv.Perm.sign τ : ℤ)) *
          (algebraMap ℤ R (Equiv.Perm.sign σ : ℤ) * ∏ r : Fin m, A (τ (σ (r, 0))) (τ (σ (r, 1)))) := by
            rw [hsq, one_mul]
    _ = algebraMap ℤ R (Equiv.Perm.sign τ : ℤ) *
          (algebraMap ℤ R (Equiv.Perm.sign τ : ℤ) * algebraMap ℤ R (Equiv.Perm.sign σ : ℤ) *
            ∏ r : Fin m, A (τ (σ (r, 0))) (τ (σ (r, 1)))) := by ring

lemma pfaffian_eq_zero_of_eq_row {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ)
    {A : Matrix (Fin m × Fin 2) (Fin m × Fin 2) R}
    (hskew : IsSkew A) {a b : Fin m × Fin 2} (hab : a ≠ b)
    (hrow : ∀ z, A a z = A b z) :
    pfaffian m A = 0 := by
  have hcol : ∀ z, A z a = A z b := fun z => by
    rw [hskew.1 a z, hskew.1 b z, hrow z]
  have hsub : A.submatrix (Equiv.swap a b) (Equiv.swap a b) = A := by
    ext x y
    simp only [Matrix.submatrix_apply]
    by_cases hxa : x = a
    · rw [hxa, Equiv.swap_apply_left]
      by_cases hya : y = a
      · rw [hya, Equiv.swap_apply_left, hskew.2, hskew.2]
      · by_cases hyb : y = b
        · rw [hyb, Equiv.swap_apply_right, ← hrow a, hskew.2 a, hrow b, hskew.2 b]
        · rw [Equiv.swap_apply_of_ne_of_ne hya hyb, hrow y]
    · by_cases hxb : x = b
      · rw [hxb, Equiv.swap_apply_right]
        by_cases hya : y = a
        · rw [hya, Equiv.swap_apply_left, hrow b, hskew.2 b, ← hrow a, hskew.2 a]
        · by_cases hyb : y = b
          · rw [hyb, Equiv.swap_apply_right, hskew.2, hskew.2]
          · rw [Equiv.swap_apply_of_ne_of_ne hya hyb, hrow y]
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
        by_cases hya : y = a
        · rw [hya, Equiv.swap_apply_left, hcol x]
        · by_cases hyb : y = b
          · rw [hyb, Equiv.swap_apply_right, hcol x]
          · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
  have hneg := pfaffian_submatrix_perm m A (Equiv.swap a b)
  rw [hsub, Equiv.Perm.sign_swap hab] at hneg
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at hneg
  have h2 : (2 : ℚ) • pfaffian m A = 0 := by
    have : pfaffian m A + pfaffian m A = 0 := by
      conv_lhs => rhs; rw [hneg]
      exact add_neg_cancel _
    rw [two_smul, ← this]
  calc pfaffian m A = ((2 : ℚ)⁻¹ * (2 : ℚ)) • pfaffian m A := by norm_num
    _ = (2 : ℚ)⁻¹ • ((2 : ℚ) • pfaffian m A) := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

lemma pfaffian_eq_zero_of_zero_row {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ)
    {A : Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) R}
    (hskew : IsSkew A) (hzero : ∀ z, A (0, 0) z = 0) :
    pfaffian (m + 1) A = 0 := by
  unfold pfaffian
  rw [Finset.sum_eq_zero, smul_zero]
  intro σ _
  have hprod : ∏ r : Fin (m + 1), A (σ (r, 0)) (σ (r, 1)) = 0 := by
    let p := σ.symm (0, 0)
    refine Finset.prod_eq_zero (Finset.mem_univ p.1) ?_
    rcases fin_two_eq p.2 with h0 | h1
    · have hp : σ (p.1, 0) = (0, 0) := by
        have : (p.1, (0 : Fin 2)) = p := Prod.ext rfl h0.symm
        rw [this]; exact σ.apply_symm_apply _
      rw [hp, hzero]
    · have hp : σ (p.1, 1) = (0, 0) := by
        have : (p.1, (1 : Fin 2)) = p := Prod.ext rfl h1.symm
        rw [this]; exact σ.apply_symm_apply _
      rw [hp, hskew.1, hzero, neg_zero]
  rw [hprod, smul_zero]

/-- Elementary congruence `E_{a, b}(c) * A * E_{a, b}(c)ᵀ` adding `c` times row/col `b` to row/col `a`. -/
def transvectCong {α R : Type*} [CommRing R] [DecidableEq α]
    (A : Matrix α α R) (a b : α) (c : R) : Matrix α α R :=
  fun x y =>
    A x y + (if x = a then c * A b y else 0) + (if y = a then c * A x b else 0)

lemma transvectCong_eq_mul {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    {A : Matrix α α R} (hskew : IsSkew A) {a b : α} (_hab : a ≠ b) (c : R) :
    transvectCong A a b c =
      (1 + Matrix.single a b c) * A * Matrix.transpose (1 + Matrix.single a b c) := by
  ext x y
  simp only [transvectCong, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply, Matrix.transpose_apply]
  have h1 : ∀ z, ∑ w : α, ((if x = w then (1 : R) else 0) + if a = x ∧ b = w then c else 0) * A w z =
      A x z + if x = a then c * A b z else 0 := by
    intro z
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single x]
      · simp
      · intro w _ hwx; simp [Ne.symm hwx]
      · intro h; exact (h (Finset.mem_univ x)).elim
    · rw [Finset.sum_eq_single b]
      · by_cases hxa : x = a
        · simp [hxa]
        · simp [hxa, Ne.symm hxa]
      · intro w _ hwb; simp [Ne.symm hwb]
      · intro h; exact (h (Finset.mem_univ b)).elim
  simp_rw [h1]
  have h2 : ∑ z : α, (A x z + if x = a then c * A b z else 0) *
        ((if y = z then (1 : R) else 0) + if a = y ∧ b = z then c else 0) =
      (A x y + if x = a then c * A b y else 0) +
        ((if y = a then c * A x b else 0) +
        (if x = a ∧ y = a then c * c * A b b else 0)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hzy; simp [Ne.symm hzy]
      · intro h; exact (h (Finset.mem_univ y)).elim
    · rw [Finset.sum_eq_single b]
      · by_cases hxa : x = a <;> by_cases hya : y = a
        · simp [hxa, hya]; ring
        · simp [hxa, hya, Ne.symm hya]
        · simp [hxa, hya]; ring
        · simp [hxa, hya, Ne.symm hya]
      · intro z _ hzb; simp [Ne.symm hzb]
      · intro h; exact (h (Finset.mem_univ b)).elim
  rw [h2, hskew.2 b]
  simp

lemma isSkew_transvectCong {α R : Type*} [DecidableEq α] [CommRing R]
    {A : Matrix α α R} (hskew : IsSkew A) (a b : α) (c : R) :
    IsSkew (transvectCong A a b c) := by
  constructor
  · intro x y
    simp only [transvectCong]
    rw [hskew.1 x y, hskew.1 y b, hskew.1 x b]
    by_cases hxa : x = a <;> by_cases hya : y = a <;> simp [hxa, hya] <;> ring
  · intro x
    simp only [transvectCong, hskew.2 x, zero_add]
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte, hskew.1 b a]; ring
    · simp [hxa]

lemma det_transvectCong {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    {A : Matrix α α R} (hskew : IsSkew A) {a b : α} (hab : a ≠ b) (c : R) :
    (transvectCong A a b c).det = A.det := by
  rw [transvectCong_eq_mul hskew hab c, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hdetE : (1 + Matrix.single a b c : Matrix α α R).det = 1 := by
    rw [Matrix.det_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm α)]
    · simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq,
        Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
      refine Finset.prod_eq_one fun x _ => ?_
      have : ¬ (a = x ∧ b = x) := fun h => hab (h.1.trans h.2.symm)
      simp [this]
    · intro σ _ hσ
      have hex : ∃ x : α, σ x ≠ x := by
        by_contra h
        push Not at h
        exact hσ (Equiv.ext h)
      rcases hex with ⟨x₀, hx₀⟩
      have hprod : ∏ x : α, (1 + Matrix.single a b c : Matrix α α R) (σ x) x = 0 := by
        by_cases h0 : a = σ x₀ ∧ b = x₀
        · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
          have hσa : σ a ≠ a := by
            intro h
            have hx0 : x₀ = a := σ.injective (h0.1.symm.trans h.symm)
            exact hab (hx0.symm.trans h0.2.symm)
          simp [Matrix.add_apply, hσa, hab.symm]
        · refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
          simp [Matrix.add_apply, hx₀, h0]
      rw [hprod, smul_zero]
    · intro h; exact (h (Finset.mem_univ 1)).elim
  rw [hdetE, one_mul, mul_one]

lemma pfaffian_transvectCong {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ)
    {A : Matrix (Fin m × Fin 2) (Fin m × Fin 2) R}
    (hskew : IsSkew A) {a b : Fin m × Fin 2} (hab : a ≠ b) (c : R) :
    pfaffian m (transvectCong A a b c) = pfaffian m A := by
  -- Define `A_repl` replacing row/col `a` by row/col `b` (with `0` at `(a, a)`).
  let Arepl : Matrix (Fin m × Fin 2) (Fin m × Fin 2) R := fun x y =>
    if x = a ∧ y = a then 0
    else if x = a then A b y
    else if y = a then A x b
    else A x y
  have hrepl_skew : IsSkew Arepl := by
    constructor
    · intro x y
      simp only [Arepl]
      by_cases hxa : x = a <;> by_cases hya : y = a
      · simp [hxa, hya]
      · simp only [hxa, hya, and_false, false_and, ↓reduceIte]; exact hskew.1 b y
      · simp only [hxa, hya, and_false, false_and, ↓reduceIte]; exact hskew.1 x b
      · simp only [hxa, hya, and_false, ↓reduceIte]; exact hskew.1 x y
    · intro x
      simp only [Arepl]
      by_cases hxa : x = a <;> simp [hxa, hskew.2]
  have hrepl_row : ∀ z, Arepl a z = Arepl b z := by
    intro z
    simp only [Arepl, hab.symm, false_and, ↓reduceIte, true_and]
    by_cases hza : z = a
    · subst hza; simp [hskew.2]
    · simp [hza]
  have hrepl_pf : pfaffian m Arepl = 0 :=
    pfaffian_eq_zero_of_eq_row m hrepl_skew hab hrepl_row
  -- For every permutation `σ`, `a` appears in exactly one pair `r₀ = (σ.symm a).1`,
  -- so the product splits linearly as `∏ A + c * ∏ Arepl`.
  have hsplit : ∀ σ : Equiv.Perm (Fin m × Fin 2),
      ∏ r : Fin m, transvectCong A a b c (σ (r, 0)) (σ (r, 1)) =
        (∏ r : Fin m, A (σ (r, 0)) (σ (r, 1))) +
        c * (∏ r : Fin m, Arepl (σ (r, 0)) (σ (r, 1))) := by
    intro σ
    let p := σ.symm a
    let r₀ := p.1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    rw [← Finset.mul_prod_erase Finset.univ (fun r => A (σ (r, 0)) (σ (r, 1))) (Finset.mem_univ r₀)]
    rw [← Finset.mul_prod_erase Finset.univ (fun r => Arepl (σ (r, 0)) (σ (r, 1))) (Finset.mem_univ r₀)]
    have hother : ∀ r ∈ Finset.univ.erase r₀,
        transvectCong A a b c (σ (r, 0)) (σ (r, 1)) = A (σ (r, 0)) (σ (r, 1)) ∧
        Arepl (σ (r, 0)) (σ (r, 1)) = A (σ (r, 0)) (σ (r, 1)) := by
      intro r hr
      have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
      have h0 : σ (r, 0) ≠ a := by
        intro h
        have h1 : (r, (0 : Fin 2)) = p := by simpa [p] using congr_arg σ.symm h
        exact hne (congr_arg Prod.fst h1)
      have h1 : σ (r, 1) ≠ a := by
        intro h
        have h2 : (r, (1 : Fin 2)) = p := by simpa [p] using congr_arg σ.symm h
        exact hne (congr_arg Prod.fst h2)
      simp [transvectCong, Arepl, h0, h1]
    have hprod_eq1 : ∏ r ∈ Finset.univ.erase r₀, transvectCong A a b c (σ (r, 0)) (σ (r, 1)) =
        ∏ r ∈ Finset.univ.erase r₀, A (σ (r, 0)) (σ (r, 1)) :=
      Finset.prod_congr rfl fun r hr => (hother r hr).1
    have hprod_eq2 : ∏ r ∈ Finset.univ.erase r₀, Arepl (σ (r, 0)) (σ (r, 1)) =
        ∏ r ∈ Finset.univ.erase r₀, A (σ (r, 0)) (σ (r, 1)) :=
      Finset.prod_congr rfl fun r hr => (hother r hr).2
    have hpair : transvectCong A a b c (σ (r₀, 0)) (σ (r₀, 1)) =
        A (σ (r₀, 0)) (σ (r₀, 1)) + c * Arepl (σ (r₀, 0)) (σ (r₀, 1)) := by
      rcases fin_two_eq p.2 with hp0 | hp1
      · have hσ0 : σ (r₀, 0) = a := by
          have : (r₀, (0 : Fin 2)) = p := Prod.ext rfl hp0.symm
          rw [this]; exact σ.apply_symm_apply a
        have hσ1 : σ (r₀, 1) ≠ a := by
          intro h
          have : (r₀, (1 : Fin 2)) = (r₀, (0 : Fin 2)) := σ.injective (h.trans hσ0.symm)
          exact Fin.zero_ne_one.symm (congr_arg Prod.snd this)
        simp [transvectCong, Arepl, hσ0, hσ1]
      · have hσ1 : σ (r₀, 1) = a := by
          have : (r₀, (1 : Fin 2)) = p := Prod.ext rfl hp1.symm
          rw [this]; exact σ.apply_symm_apply a
        have hσ0 : σ (r₀, 0) ≠ a := by
          intro h
          have : (r₀, (0 : Fin 2)) = (r₀, (1 : Fin 2)) := σ.injective (h.trans hσ1.symm)
          exact Fin.zero_ne_one (congr_arg Prod.snd this)
        simp [transvectCong, Arepl, hσ0, hσ1]
    rw [hprod_eq1, hprod_eq2, hpair]
    ring
  unfold pfaffian
  simp_rw [hsplit, smul_add, Finset.sum_add_distrib, smul_add]
  have hzero : ((2 ^ m * m.factorial : ℚ)⁻¹) •
      ∑ σ : Equiv.Perm (Fin m × Fin 2),
        (Equiv.Perm.sign σ : ℤ) • (c * ∏ r : Fin m, Arepl (σ (r, 0)) (σ (r, 1))) = 0 := by
    have hpull : ∀ σ : Equiv.Perm (Fin m × Fin 2),
        (Equiv.Perm.sign σ : ℤ) • (c * ∏ r : Fin m, Arepl (σ (r, 0)) (σ (r, 1))) =
        c * ((Equiv.Perm.sign σ : ℤ) • ∏ r : Fin m, Arepl (σ (r, 0)) (σ (r, 1))) := fun σ => by
      simp only [zsmul_eq_mul]; ring
    simp_rw [hpull, ← Finset.mul_sum]
    have : ((2 ^ m * m.factorial : ℚ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin m × Fin 2),
          (Equiv.Perm.sign σ : ℤ) • ∏ r : Fin m, Arepl (σ (r, 0)) (σ (r, 1)) = 0 := hrepl_pf
    rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def, this, mul_zero]
  rw [hzero, add_zero]

/-- Embedding `Fin m × Fin 2 ↪ Fin (m + 1) × Fin 2` shifting the first coordinate by `Fin.succ`. -/
def shiftPair {m : ℕ} (x : Fin m × Fin 2) : Fin (m + 1) × Fin 2 :=
  (x.1.succ, x.2)

lemma shiftPair_injective {m : ℕ} : Function.Injective (@shiftPair m) := fun x y h =>
  Prod.ext (Fin.succ_injective _ (congr_arg Prod.fst h)) (by simpa [shiftPair] using congr_arg Prod.snd h)

lemma shiftPair_pred {m : ℕ} (y : Fin (m + 1) × Fin 2) (hy : y.1 ≠ 0) :
    shiftPair (y.1.pred hy, y.2) = y :=
  Prod.ext (Fin.succ_pred _ hy) rfl

/-- Lower-right `(2m) × (2m)` block of a `(2(m+1)) × (2(m+1))` matrix. -/
def tailBlock {R : Type*} {m : ℕ}
    (A : Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) R) :
    Matrix (Fin m × Fin 2) (Fin m × Fin 2) R :=
  fun x y => A (shiftPair x) (shiftPair y)

lemma isSkew_tailBlock {R : Type*} [Ring R] {m : ℕ}
    {A : Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) R}
    (hskew : IsSkew A) : IsSkew (tailBlock A) :=
  ⟨fun _ _ => hskew.1 _ _, fun _ => hskew.2 _⟩

/-- Swap pair `0` and pair `r₀` in `Fin (m + 1) × Fin 2` (an even permutation!). -/
def swapBlock0 {m : ℕ} (r₀ : Fin (m + 1)) : Equiv.Perm (Fin (m + 1) × Fin 2) :=
  Equiv.prodCongr (Equiv.swap 0 r₀) (Equiv.refl (Fin 2))

lemma sign_swapBlock0 {m : ℕ} (r₀ : Fin (m + 1)) :
    Equiv.Perm.sign (swapBlock0 r₀) = 1 := by
  by_cases h : r₀ = 0
  · subst h
    have : swapBlock0 (0 : Fin (m + 1)) = 1 := by
      ext ⟨r, k⟩ <;> simp [swapBlock0]
    rw [this, map_one]
  · have hdecomp : swapBlock0 r₀ =
        Equiv.swap ((0 : Fin (m + 1)), (0 : Fin 2)) (r₀, 0) *
        Equiv.swap ((0 : Fin (m + 1)), (1 : Fin 2)) (r₀, 1) := by
      ext ⟨r, k⟩
      · fin_cases k
        · by_cases hr0 : r = 0
          · subst hr0; simp [swapBlock0, Equiv.swap_apply_of_ne_of_ne]
          · by_cases hrr : r = r₀
            · subst hrr; simp [swapBlock0, Equiv.swap_apply_of_ne_of_ne]
            · simp [swapBlock0, Equiv.swap_apply_of_ne_of_ne, hr0, hrr]
        · by_cases hr0 : r = 0
          · subst hr0; simp [swapBlock0, Equiv.swap_apply_of_ne_of_ne]
          · by_cases hrr : r = r₀
            · subst hrr; simp [swapBlock0, Equiv.swap_apply_of_ne_of_ne]
            · simp [swapBlock0, Equiv.swap_apply_of_ne_of_ne, hr0, hrr]
      · fin_cases k
        · by_cases hr0 : r = 0
          · subst hr0; simp [swapBlock0, Equiv.swap_apply_of_ne_of_ne]
          · by_cases hrr : r = r₀
            · subst hrr; simp [swapBlock0, Equiv.swap_apply_of_ne_of_ne]
            · simp [swapBlock0, Equiv.swap_apply_of_ne_of_ne, hr0, hrr]
        · by_cases hr0 : r = 0
          · subst hr0; simp [swapBlock0, Equiv.swap_apply_of_ne_of_ne]
          · by_cases hrr : r = r₀
            · subst hrr; simp [swapBlock0, Equiv.swap_apply_of_ne_of_ne]
            · simp [swapBlock0, Equiv.swap_apply_of_ne_of_ne, hr0, hrr]
    rw [hdecomp, map_mul, Equiv.Perm.sign_swap, Equiv.Perm.sign_swap]
    · simp
    · intro heq; exact h (congr_arg Prod.fst heq).symm
    · intro heq; exact h (congr_arg Prod.fst heq).symm

/-- Extend a permutation `σ'` on `Fin m × Fin 2` to `Fin (m + 1) × Fin 2` fixing `(0, 0)` and `(0, 1)`. -/
def liftPerm0 {m : ℕ} (σ' : Equiv.Perm (Fin m × Fin 2)) : Equiv.Perm (Fin (m + 1) × Fin 2) where
  toFun p := Fin.cases (0, p.2) (fun r => shiftPair (σ' (r, p.2))) p.1
  invFun p := Fin.cases (0, p.2) (fun r => shiftPair (σ'.symm (r, p.2))) p.1
  left_inv p := by
    rcases p with ⟨r, k⟩
    refine Fin.cases ?_ ?_ r
    · simp
    · intro r'
      simp [shiftPair]
  right_inv p := by
    rcases p with ⟨r, k⟩
    refine Fin.cases ?_ ?_ r
    · simp
    · intro r'
      simp [shiftPair]

lemma liftPerm0_mul {m : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin m × Fin 2)) :
    liftPerm0 (σ₁ * σ₂) = liftPerm0 σ₁ * liftPerm0 σ₂ := by
  ext ⟨r, k⟩
  · refine Fin.cases ?_ ?_ r
    · simp [liftPerm0]
    · intro r'; simp [liftPerm0, shiftPair]
  · refine Fin.cases ?_ ?_ r
    · simp [liftPerm0]
    · intro r'; simp [liftPerm0, shiftPair]

lemma sign_liftPerm0 {m : ℕ} (σ' : Equiv.Perm (Fin m × Fin 2)) :
    Equiv.Perm.sign (liftPerm0 σ') = Equiv.Perm.sign σ' := by
  let φ : Equiv.Perm (Fin m × Fin 2) →* Equiv.Perm (Fin (m + 1) × Fin 2) :=
    { toFun := liftPerm0
      map_one' := by
        ext ⟨r, k⟩
        · refine Fin.cases ?_ ?_ r <;> simp [liftPerm0, shiftPair]
        · refine Fin.cases ?_ ?_ r <;> simp [liftPerm0, shiftPair]
      map_mul' := liftPerm0_mul }
  change Equiv.Perm.sign (φ σ') = Equiv.Perm.sign σ'
  induction σ' using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
      rw [map_mul, map_mul, map_mul, ih]
      congr 1
      have hswap : φ (Equiv.swap x y) = Equiv.swap (shiftPair x) (shiftPair y) := by
        apply Equiv.ext
        intro ⟨r, k⟩
        refine Fin.cases ?_ ?_ r
        · have h1 : ((0 : Fin (m + 1)), k) ≠ shiftPair x := fun h =>
            Fin.succ_ne_zero x.1 (congr_arg Prod.fst h).symm
          have h2 : ((0 : Fin (m + 1)), k) ≠ shiftPair y := fun h =>
            Fin.succ_ne_zero y.1 (congr_arg Prod.fst h).symm
          simp [φ, liftPerm0, Equiv.swap_apply_of_ne_of_ne h1 h2]
        · intro r'
          change shiftPair (Equiv.swap x y (r', k)) = Equiv.swap (shiftPair x) (shiftPair y) (shiftPair (r', k))
          by_cases hx : (r', k) = x
          · rw [hx, Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases hy : (r', k) = y
            · rw [hy, Equiv.swap_apply_right, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hx hy,
                Equiv.swap_apply_of_ne_of_ne (shiftPair_injective.ne hx) (shiftPair_injective.ne hy)]
      rw [hswap, Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap]
      exact shiftPair_injective.ne hxy

lemma pfaffian_block_first {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ)
    {A : Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) R}
    (hskew : IsSkew A)
    (h0 : ∀ z, z ≠ (0, 1) → A (0, 0) z = 0)
    (_h1 : ∀ z, z ≠ (0, 0) → A (0, 1) z = 0) :
    pfaffian (m + 1) A = A (0, 0) (0, 1) * pfaffian m (tailBlock A) := by
  let good : Finset (Equiv.Perm (Fin (m + 1) × Fin 2)) :=
    Finset.univ.filter fun σ => (σ.symm (0, 0)).1 = (σ.symm (0, 1)).1
  have hsum_good :
      ∑ σ : Equiv.Perm (Fin (m + 1) × Fin 2),
          (Equiv.Perm.sign σ : ℤ) • ∏ r : Fin (m + 1), A (σ (r, 0)) (σ (r, 1)) =
      ∑ σ ∈ good,
          (Equiv.Perm.sign σ : ℤ) • ∏ r : Fin (m + 1), A (σ (r, 0)) (σ (r, 1)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hnot => ?_
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    let p := σ.symm (0, 0)
    have hprod : ∏ r : Fin (m + 1), A (σ (r, 0)) (σ (r, 1)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ p.1) ?_
      rcases fin_two_eq p.2 with hp0 | hp1
      · have hσ0 : σ (p.1, 0) = (0, 0) := by
          have : (p.1, (0 : Fin 2)) = p := Prod.ext rfl hp0.symm
          rw [this]; exact σ.apply_symm_apply _
        have hσ1 : σ (p.1, 1) ≠ (0, 1) := by
          intro h
          have h1 : σ.symm (0, 1) = (p.1, (1 : Fin 2)) := σ.symm_apply_eq.mpr h.symm
          exact hnot (show (σ.symm (0, 0)).1 = (σ.symm (0, 1)).1 from (congr_arg Prod.fst h1).symm)
        rw [hσ0, h0 _ hσ1]
      · have hσ1 : σ (p.1, 1) = (0, 0) := by
          have : (p.1, (1 : Fin 2)) = p := Prod.ext rfl hp1.symm
          rw [this]; exact σ.apply_symm_apply _
        have hσ0 : σ (p.1, 0) ≠ (0, 1) := by
          intro h
          have h1 : σ.symm (0, 1) = (p.1, (0 : Fin 2)) := σ.symm_apply_eq.mpr h.symm
          exact hnot (show (σ.symm (0, 0)).1 = (σ.symm (0, 1)).1 from (congr_arg Prod.fst h1).symm)
        rw [hσ1, hskew.1, h0 _ hσ0, neg_zero]
    rw [hprod, smul_zero]
  -- Biject `Fin (m + 1) × Bool × Perm (Fin m × Fin 2)` with `good`:
  -- `(r₀, flip, σ') ↦ (if flip then swap (0,0) (0,1) else 1) * liftPerm0 σ' * swapBlock0 r₀`.
  let mkPerm (t : Fin (m + 1) × Bool × Equiv.Perm (Fin m × Fin 2)) :
      Equiv.Perm (Fin (m + 1) × Fin 2) :=
    (if t.2.1 then Equiv.swap ((0 : Fin (m + 1)), (0 : Fin 2)) (0, 1) else 1) *
      liftPerm0 t.2.2 * swapBlock0 t.1
  have hgood_sum :
      ∑ σ ∈ good, (Equiv.Perm.sign σ : ℤ) • ∏ r : Fin (m + 1), A (σ (r, 0)) (σ (r, 1)) =
      ∑ t : Fin (m + 1) × Bool × Equiv.Perm (Fin m × Fin 2),
        A (0, 0) (0, 1) *
          ((Equiv.Perm.sign t.2.2 : ℤ) • ∏ r : Fin m, tailBlock A (t.2.2 (r, 0)) (t.2.2 (r, 1))) := by
    symm
    refine Finset.sum_bij (fun t _ => mkPerm t) ?_ ?_ ?_ ?_
    · intro t _
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
      have h0' : mkPerm t (t.1, 0) = if t.2.1 then (0, 1) else (0, 0) := by
        cases h : t.2.1 <;> simp [mkPerm, swapBlock0, liftPerm0, h]
      have h1' : mkPerm t (t.1, 1) = if t.2.1 then (0, 0) else (0, 1) := by
        cases h : t.2.1 <;> simp [mkPerm, swapBlock0, liftPerm0, h]
      cases h : t.2.1
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at h0' h1'
        have e0 : (mkPerm t).symm (0, 0) = (t.1, 0) := (mkPerm t).symm_apply_eq.mpr h0'.symm
        have e1 : (mkPerm t).symm (0, 1) = (t.1, 1) := (mkPerm t).symm_apply_eq.mpr h1'.symm
        rw [e0, e1]
      · simp only [h, ↓reduceIte] at h0' h1'
        have e0 : (mkPerm t).symm (0, 0) = (t.1, 1) := (mkPerm t).symm_apply_eq.mpr h1'.symm
        have e1 : (mkPerm t).symm (0, 1) = (t.1, 0) := (mkPerm t).symm_apply_eq.mpr h0'.symm
        rw [e0, e1]
    · intro t₁ _ t₂ _ heq
      have hr : t₁.1 = t₂.1 := by
        have h0' : mkPerm t₁ (t₁.1, 0) = (0, if t₁.2.1 then 1 else 0) := by
          cases h : t₁.2.1 <;> simp [mkPerm, swapBlock0, liftPerm0, h]
        have h0'' : mkPerm t₂ (t₁.1, 0) = (0, if t₁.2.1 then 1 else 0) := by rw [← heq, h0']
        by_contra hne
        have hne' : Equiv.swap 0 t₂.1 t₁.1 ≠ 0 := by
          intro hz
          have : t₁.1 = t₂.1 := by
            have := congr_arg (Equiv.swap 0 t₂.1) hz
            simpa using this
          exact hne this
        obtain ⟨r', hr'⟩ := Fin.exists_succ_eq_of_ne_zero hne'
        have hfst : (mkPerm t₂ (t₁.1, 0)).1 = (t₂.2.2 (r', 0)).1.succ := by
          cases h : t₂.2.1 <;>
            simp [mkPerm, swapBlock0, liftPerm0, ← hr', shiftPair, h,
              Equiv.swap_apply_of_ne_of_ne, Fin.succ_ne_zero]
        rw [h0''] at hfst
        exact Fin.succ_ne_zero _ hfst.symm
      rcases t₁ with ⟨r₁, f₁, σ₁⟩
      rcases t₂ with ⟨r₂, f₂, σ₂⟩
      dsimp at hr
      subst hr
      have hf : f₁ = f₂ := by
        have hval := congr_arg (fun σ => σ (r₁, 0)) heq
        cases f₁ <;> cases f₂ <;> simp [mkPerm, swapBlock0, liftPerm0] at hval ⊢
      subst hf
      have hσ : σ₁ = σ₂ := by
        apply Equiv.ext
        intro x
        have hsw : swapBlock0 r₁ (swapBlock0 r₁ (shiftPair x)) = shiftPair x := by
          apply Prod.ext <;> simp [swapBlock0]
        have hval := congr_arg (fun σ => σ (swapBlock0 r₁ (shiftPair x))) heq
        cases f₁
        · simp only [mkPerm, Bool.false_eq_true, ↓reduceIte, one_mul, Equiv.Perm.coe_mul,
            Function.comp_apply, hsw] at hval
          have h2 : liftPerm0 σ₁ (shiftPair x) = liftPerm0 σ₂ (shiftPair x) := hval
          have h3 : shiftPair (σ₁ x) = shiftPair (σ₂ x) := by simpa [liftPerm0, shiftPair] using h2
          exact shiftPair_injective h3
        · simp only [mkPerm, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply, hsw] at hval
          have h1 := (Equiv.swap ((0 : Fin (m + 1)), (0 : Fin 2)) (0, 1)).injective hval
          have h3 : shiftPair (σ₁ x) = shiftPair (σ₂ x) := by simpa [liftPerm0, shiftPair] using h1
          exact shiftPair_injective h3
      subst hσ; rfl
    · intro σ hσ
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      let r₀ := (σ.symm (0, 0)).1
      let flip : Bool := decide ((σ.symm (0, 0)).2 = 1)
      let τ := (if flip then Equiv.swap ((0 : Fin (m + 1)), (0 : Fin 2)) (0, 1) else 1) *
        σ * swapBlock0 r₀
      have hτ00 : τ (0, 0) = (0, 0) := by
        have hp : σ.symm (0, 0) = (r₀, (σ.symm (0, 0)).2) := rfl
        rcases fin_two_eq (σ.symm (0, 0)).2 with h0' | h1'
        · have hfl : flip = false := by simp [flip, h0']
          have hσr : σ (r₀, 0) = (0, 0) := by
            have : (r₀, (0 : Fin 2)) = σ.symm (0, 0) := Prod.ext rfl h0'.symm
            rw [this]; exact σ.apply_symm_apply _
          simp [τ, hfl, swapBlock0, hσr]
        · have hfl : flip = true := by simp [flip, h1']
          have hσr1 : σ (r₀, 1) = (0, 0) := by
            have : (r₀, (1 : Fin 2)) = σ.symm (0, 0) := Prod.ext rfl h1'.symm
            rw [this]; exact σ.apply_symm_apply _
          have hσr0 : σ (r₀, 0) = (0, 1) := by
            have hne : (σ.symm (0, 1)).2 ≠ 1 := by
              intro h
              have : σ.symm (0, 1) = σ.symm (0, 0) := Prod.ext hσ.symm (h.trans h1'.symm)
              exact Fin.zero_ne_one.symm (congr_arg Prod.snd (σ.symm.injective this))
            have h2 : (σ.symm (0, 1)).2 = 0 := by
              rcases fin_two_eq (σ.symm (0, 1)).2 with h | h
              · exact h
              · exact (hne h).elim
            have : (r₀, (0 : Fin 2)) = σ.symm (0, 1) := Prod.ext hσ h2.symm
            rw [this]; exact σ.apply_symm_apply _
          simp [τ, hfl, swapBlock0, hσr0]
      have hτ01 : τ (0, 1) = (0, 1) := by
        rcases fin_two_eq (σ.symm (0, 0)).2 with h0' | h1'
        · have hfl : flip = false := by simp [flip, h0']
          have hne : (σ.symm (0, 1)).2 ≠ 0 := by
            intro h
            have : σ.symm (0, 1) = σ.symm (0, 0) := Prod.ext hσ.symm (h.trans h0'.symm)
            exact Fin.zero_ne_one.symm (congr_arg Prod.snd (σ.symm.injective this))
          have h2 : (σ.symm (0, 1)).2 = 1 := by
            rcases fin_two_eq (σ.symm (0, 1)).2 with h | h
            · exact (hne h).elim
            · exact h
          have hσr1 : σ (r₀, 1) = (0, 1) := by
            have : (r₀, (1 : Fin 2)) = σ.symm (0, 1) := Prod.ext hσ h2.symm
            rw [this]; exact σ.apply_symm_apply _
          simp [τ, hfl, swapBlock0, hσr1]
        · have hfl : flip = true := by simp [flip, h1']
          have hσr1 : σ (r₀, 1) = (0, 0) := by
            have : (r₀, (1 : Fin 2)) = σ.symm (0, 0) := Prod.ext rfl h1'.symm
            rw [this]; exact σ.apply_symm_apply _
          simp [τ, hfl, swapBlock0, hσr1]
      have hτ_ne0 : ∀ x : Fin m × Fin 2, (τ (shiftPair x)).1 ≠ 0 := by
        intro x hx
        rcases fin_two_eq (τ (shiftPair x)).2 with h2 | h2
        · have he : τ (shiftPair x) = (0, 0) := Prod.ext hx h2
          have := τ.injective (he.trans hτ00.symm)
          exact Fin.succ_ne_zero x.1 (congr_arg Prod.fst this)
        · have he : τ (shiftPair x) = (0, 1) := Prod.ext hx h2
          have := τ.injective (he.trans hτ01.symm)
          exact Fin.succ_ne_zero x.1 (congr_arg Prod.fst this)
      have hτinv_ne0 : ∀ x : Fin m × Fin 2, (τ.symm (shiftPair x)).1 ≠ 0 := by
        intro x hx
        rcases fin_two_eq (τ.symm (shiftPair x)).2 with h2 | h2
        · have he : τ.symm (shiftPair x) = (0, 0) := Prod.ext hx h2
          have := congr_arg τ he
          rw [τ.apply_symm_apply, hτ00] at this
          exact Fin.succ_ne_zero x.1 (congr_arg Prod.fst this)
        · have he : τ.symm (shiftPair x) = (0, 1) := Prod.ext hx h2
          have := congr_arg τ he
          rw [τ.apply_symm_apply, hτ01] at this
          exact Fin.succ_ne_zero x.1 (congr_arg Prod.fst this)
      let σ' : Equiv.Perm (Fin m × Fin 2) :=
        { toFun := fun x => ((τ (shiftPair x)).1.pred (hτ_ne0 x), (τ (shiftPair x)).2)
          invFun := fun x => ((τ.symm (shiftPair x)).1.pred (hτinv_ne0 x), (τ.symm (shiftPair x)).2)
          left_inv := fun x => shiftPair_injective (by
            dsimp only
            rw [shiftPair_pred, shiftPair_pred, τ.symm_apply_apply])
          right_inv := fun x => shiftPair_injective (by
            dsimp only
            rw [shiftPair_pred, shiftPair_pred, τ.apply_symm_apply]) }
      have hlift : liftPerm0 σ' = τ := by
        ext ⟨r, k⟩
        · refine Fin.cases ?_ ?_ r
          · fin_cases k <;> simp [liftPerm0, hτ00, hτ01]
          · intro r'; simp [liftPerm0, shiftPair, σ']
        · refine Fin.cases ?_ ?_ r
          · fin_cases k <;> simp [liftPerm0, hτ00, hτ01]
          · intro r'; simp [liftPerm0, shiftPair, σ']
      refine ⟨(r₀, flip, σ'), Finset.mem_univ _, ?_⟩
      simp only [mkPerm, hlift, τ]
      have hsw2 : swapBlock0 r₀ * swapBlock0 r₀ = 1 := by
        ext ⟨r, k⟩ <;> simp [swapBlock0]
      have hfl2 : (if flip then Equiv.swap ((0 : Fin (m + 1)), (0 : Fin 2)) (0, 1) else 1) *
          (if flip then Equiv.swap ((0 : Fin (m + 1)), (0 : Fin 2)) (0, 1) else 1) = 1 := by
        cases flip <;> simp
      calc (if flip then Equiv.swap ((0 : Fin (m + 1)), (0 : Fin 2)) (0, 1) else 1) *
            ((if flip then Equiv.swap ((0 : Fin (m + 1)), (0 : Fin 2)) (0, 1) else 1) *
              σ * swapBlock0 r₀) * swapBlock0 r₀
          = ((if flip then Equiv.swap ((0 : Fin (m + 1)), (0 : Fin 2)) (0, 1) else 1) *
              (if flip then Equiv.swap ((0 : Fin (m + 1)), (0 : Fin 2)) (0, 1) else 1)) *
            σ * (swapBlock0 r₀ * swapBlock0 r₀) := by group
        _ = σ := by rw [hfl2, hsw2, one_mul, mul_one]
    · intro ⟨r₀, flip, σ'⟩ _
      -- Reindex the product `∏ r : Fin (m + 1), ...` via `Equiv.swap 0 r₀`:
      have hprod_reindex :
          ∏ r : Fin (m + 1), A (mkPerm (r₀, flip, σ') (r, 0)) (mkPerm (r₀, flip, σ') (r, 1)) =
          ∏ r : Fin (m + 1),
            A (mkPerm (r₀, flip, σ') (Equiv.swap 0 r₀ r, 0))
              (mkPerm (r₀, flip, σ') (Equiv.swap 0 r₀ r, 1)) :=
        (Fintype.prod_equiv (Equiv.swap 0 r₀) _ _ (fun _ => rfl)).symm
      rw [hprod_reindex, Fin.prod_univ_succ]
      have htail : ∀ r : Fin m,
          A (mkPerm (r₀, flip, σ') (Equiv.swap 0 r₀ r.succ, 0))
            (mkPerm (r₀, flip, σ') (Equiv.swap 0 r₀ r.succ, 1)) =
          tailBlock A (σ' (r, 0)) (σ' (r, 1)) := by
        intro r
        cases flip <;> simp [mkPerm, swapBlock0, liftPerm0, tailBlock, shiftPair,
          Equiv.swap_apply_of_ne_of_ne, Fin.succ_ne_zero]
      simp_rw [htail]
      have hsign : Equiv.Perm.sign (mkPerm (r₀, flip, σ')) =
          (if flip then -1 else 1) * Equiv.Perm.sign σ' := by
        simp only [mkPerm, map_mul, sign_liftPerm0, sign_swapBlock0, mul_one]
        cases flip
        · simp
        · have hne01 : ((0 : Fin (m + 1)), (0 : Fin 2)) ≠ (0, 1) := fun h =>
            Fin.zero_ne_one (congr_arg Prod.snd h)
          simp [Equiv.Perm.sign_swap hne01]
      rw [hsign]
      cases flip
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        have h0' : mkPerm (r₀, false, σ') (Equiv.swap 0 r₀ 0, 0) = (0, 0) := by
          simp [mkPerm, swapBlock0, liftPerm0]
        have h1' : mkPerm (r₀, false, σ') (Equiv.swap 0 r₀ 0, 1) = (0, 1) := by
          simp [mkPerm, swapBlock0, liftPerm0]
        rw [h0', h1', mul_comm (A (0, 0) (0, 1)), smul_mul_assoc, mul_comm]
      · simp only [↓reduceIte, neg_mul, one_mul, Units.val_neg, neg_smul]
        have h0' : mkPerm (r₀, true, σ') (Equiv.swap 0 r₀ 0, 0) = (0, 1) := by
          simp [mkPerm, swapBlock0, liftPerm0]
        have h1' : mkPerm (r₀, true, σ') (Equiv.swap 0 r₀ 0, 1) = (0, 0) := by
          simp [mkPerm, swapBlock0, liftPerm0]
        rw [h0', h1', hskew.1 (0, 0) (0, 1), neg_mul, smul_neg, neg_neg,
          mul_comm (A (0, 0) (0, 1)), smul_mul_assoc, mul_comm]
  unfold pfaffian
  rw [hsum_good, hgood_sum]
  simp_rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  have hcast : ((m + 1 : ℕ) : R) * (2 : R) = algebraMap ℚ R (2 * (m + 1) : ℚ) := by
    simp only [map_mul, map_ofNat, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]; ring
  have hfac : ((2 ^ (m + 1) * (m + 1).factorial : ℚ)⁻¹) * (2 * (m + 1) : ℚ) =
      (2 ^ m * m.factorial : ℚ)⁻¹ := by
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (2 : ℚ) ≠ 0 := by norm_num
    have h2 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have h3 : (2 ^ m : ℚ) ≠ 0 := pow_ne_zero m h1
    have h4 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [h1, h2, h3, h4]
  let S : R := ∑ x : Equiv.Perm (Fin m × Fin 2),
    (Equiv.Perm.sign x : ℤ) • ∏ r : Fin m, tailBlock A (x (r, 0)) (x (r, 1))
  change ((2 ^ (m + 1) * (m + 1).factorial : ℚ)⁻¹) • (((m + 1 : ℕ) : R) * (2 * (A (0, 0) (0, 1) * S))) =
    A (0, 0) (0, 1) * (((2 ^ m * m.factorial : ℚ)⁻¹) • S)
  rw [Algebra.smul_def, Algebra.smul_def]
  have hmul_eq : algebraMap ℚ R (2 ^ (m + 1) * (m + 1).factorial : ℚ)⁻¹ *
      (((m + 1 : ℕ) : R) * (2 : R)) = algebraMap ℚ R (2 ^ m * m.factorial : ℚ)⁻¹ := by
    rw [hcast, ← map_mul, hfac]
  calc algebraMap ℚ R (2 ^ (m + 1) * (m + 1).factorial : ℚ)⁻¹ *
        (((m + 1 : ℕ) : R) * ((2 : R) * (A (0, 0) (0, 1) * S)))
      = (algebraMap ℚ R (2 ^ (m + 1) * (m + 1).factorial : ℚ)⁻¹ * (((m + 1 : ℕ) : R) * (2 : R))) *
          (A (0, 0) (0, 1) * S) := by ring
    _ = A (0, 0) (0, 1) * (algebraMap ℚ R (2 ^ m * m.factorial : ℚ)⁻¹ * S) := by
        rw [hmul_eq]; ring

lemma det_block_first {R : Type*} [CommRing R] (m : ℕ)
    {A : Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) R}
    (hskew : IsSkew A)
    (h0 : ∀ z, z ≠ (0, 1) → A (0, 0) z = 0)
    (h1 : ∀ z, z ≠ (0, 0) → A (0, 1) z = 0) :
    A.det = (A (0, 0) (0, 1)) ^ 2 * (tailBlock A).det := by
  rw [Matrix.det_apply, Matrix.det_apply, Finset.mul_sum]
  let good : Finset (Equiv.Perm (Fin (m + 1) × Fin 2)) :=
    Finset.univ.filter fun σ => σ (0, 0) = (0, 1) ∧ σ (0, 1) = (0, 0)
  have hsum_good :
      ∑ σ : Equiv.Perm (Fin (m + 1) × Fin 2),
          Equiv.Perm.sign σ • ∏ x : Fin (m + 1) × Fin 2, A (σ x) x =
      ∑ σ ∈ good,
          Equiv.Perm.sign σ • ∏ x : Fin (m + 1) × Fin 2, A (σ x) x := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hnot => ?_
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hnot
    have hprod : ∏ x : Fin (m + 1) × Fin 2, A (σ x) x = 0 := by
      rcases hnot with hσ0 | hσ1
      · refine Finset.prod_eq_zero (Finset.mem_univ (0, 0)) ?_
        rw [hskew.1, h0 _ hσ0, neg_zero]
      · refine Finset.prod_eq_zero (Finset.mem_univ (0, 1)) ?_
        rw [hskew.1, h1 _ hσ1, neg_zero]
    rw [hprod, smul_zero]
  rw [hsum_good]
  symm
  let sw01 : Equiv.Perm (Fin (m + 1) × Fin 2) := Equiv.swap ((0 : Fin (m + 1)), (0 : Fin 2)) (0, 1)
  refine Finset.sum_bij (fun σ' _ => sw01 * liftPerm0 σ') ?_ ?_ ?_ ?_
  · intro σ' _
    simp [good, sw01, liftPerm0]
  · intro σ₁ _ σ₂ _ heq
    have h1' : liftPerm0 σ₁ = liftPerm0 σ₂ := mul_left_cancel heq
    apply Equiv.ext
    intro x
    have := congr_arg (fun f => f (shiftPair x)) h1'
    simp only [liftPerm0, Equiv.coe_fn_mk, shiftPair, Fin.cases_succ] at this
    exact shiftPair_injective this
  · intro σ hσ
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    let τ := sw01 * σ
    have hτ00 : τ (0, 0) = (0, 0) := by simp [τ, sw01, hσ.1]
    have hτ01 : τ (0, 1) = (0, 1) := by simp [τ, sw01, hσ.2]
    have hτ_ne0 : ∀ x : Fin m × Fin 2, (τ (shiftPair x)).1 ≠ 0 := by
      intro x hx
      rcases fin_two_eq (τ (shiftPair x)).2 with h2 | h2
      · exact Fin.succ_ne_zero x.1 (congr_arg Prod.fst (τ.injective ((Prod.ext hx h2).trans hτ00.symm)))
      · exact Fin.succ_ne_zero x.1 (congr_arg Prod.fst (τ.injective ((Prod.ext hx h2).trans hτ01.symm)))
    have hτinv_ne0 : ∀ x : Fin m × Fin 2, (τ.symm (shiftPair x)).1 ≠ 0 := by
      intro x hx
      rcases fin_two_eq (τ.symm (shiftPair x)).2 with h2 | h2
      · have h0' : τ.symm (shiftPair x) = (0, 0) := Prod.ext hx h2
        have h1 := congr_arg τ h0'
        rw [τ.apply_symm_apply, hτ00] at h1
        exact Fin.succ_ne_zero x.1 (by simpa [shiftPair] using congr_arg Prod.fst h1)
      · have h0' : τ.symm (shiftPair x) = (0, 1) := Prod.ext hx h2
        have h1 := congr_arg τ h0'
        rw [τ.apply_symm_apply, hτ01] at h1
        exact Fin.succ_ne_zero x.1 (by simpa [shiftPair] using congr_arg Prod.fst h1)
    let σ' : Equiv.Perm (Fin m × Fin 2) :=
      { toFun := fun x => ((τ (shiftPair x)).1.pred (hτ_ne0 x), (τ (shiftPair x)).2)
        invFun := fun x => ((τ.symm (shiftPair x)).1.pred (hτinv_ne0 x), (τ.symm (shiftPair x)).2)
        left_inv := fun x => shiftPair_injective (by
          dsimp only
          rw [shiftPair_pred, shiftPair_pred, τ.symm_apply_apply])
        right_inv := fun x => shiftPair_injective (by
          dsimp only
          rw [shiftPair_pred, shiftPair_pred, τ.apply_symm_apply]) }
    have hlift : liftPerm0 σ' = τ := by
      ext ⟨r, k⟩
      · refine Fin.cases ?_ ?_ r
        · fin_cases k <;> simp [liftPerm0, hτ00, hτ01]
        · intro r'; simp [liftPerm0, shiftPair, σ']
      · refine Fin.cases ?_ ?_ r
        · fin_cases k <;> simp [liftPerm0, hτ00, hτ01]
        · intro r'; simp [liftPerm0, shiftPair, σ']
    refine ⟨σ', Finset.mem_univ _, ?_⟩
    rw [hlift]
    simp [τ, sw01, ← mul_assoc]
  · intro σ' _
    have hne01 : ((0 : Fin (m + 1)), (0 : Fin 2)) ≠ (0, 1) := fun h =>
      Fin.zero_ne_one (congr_arg Prod.snd h)
    have hsign : Equiv.Perm.sign (sw01 * liftPerm0 σ') = - Equiv.Perm.sign σ' := by
      rw [map_mul, sign_liftPerm0, Equiv.Perm.sign_swap hne01]
      simp
    simp only [Units.smul_def]
    rw [hsign, Units.val_neg, neg_smul]
    conv_rhs => rw [Fintype.prod_prod_type, Fin.prod_univ_succ]
    simp only [Fin.prod_univ_two, Equiv.Perm.coe_mul, Function.comp_apply, liftPerm0,
      Fin.cases_zero, Fin.cases_succ, sw01, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.coe_fn_mk]
    have htail : ∏ r : Fin m,
          A (Equiv.swap ((0 : Fin (m + 1)), (0 : Fin 2)) (0, 1) (shiftPair (σ' (r, 0)))) (r.succ, 0) *
          A (Equiv.swap ((0 : Fin (m + 1)), (0 : Fin 2)) (0, 1) (shiftPair (σ' (r, 1)))) (r.succ, 1) =
        ∏ x : Fin m × Fin 2, tailBlock A (σ' x) x := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hne : ∀ (y : Fin m × Fin 2), shiftPair y ≠ ((0 : Fin (m + 1)), (0 : Fin 2)) ∧
          shiftPair y ≠ ((0 : Fin (m + 1)), (1 : Fin 2)) := fun y =>
        ⟨fun h => Fin.succ_ne_zero y.1 (congr_arg Prod.fst h),
         fun h => Fin.succ_ne_zero y.1 (congr_arg Prod.fst h)⟩
      rw [Equiv.swap_apply_of_ne_of_ne (hne _).1 (hne _).2,
          Equiv.swap_apply_of_ne_of_ne (hne _).1 (hne _).2]
      simp only [Fin.prod_univ_two, tailBlock, shiftPair]
    rw [htail, hskew.1 (0, 0) (0, 1), zsmul_eq_mul, zsmul_eq_mul]
    ring

/-- `pfaffian A ^ 2 = A.det` for skew-symmetric matrices over a field of characteristic `0`. -/
theorem pfaffian_sq_eq_det_field {K : Type*} [Field K] [CharZero K] :
    ∀ (m : ℕ) (A : Matrix (Fin m × Fin 2) (Fin m × Fin 2) K),
      IsSkew A → (pfaffian m A) ^ 2 = A.det
  | 0, A, _ => by
      rw [pfaffian_zero, one_pow]
      simp [Matrix.det_apply]
  | m + 1, A, hskew => by
      by_cases hrow0 : ∀ z, A (0, 0) z = 0
      · rw [pfaffian_eq_zero_of_zero_row m hskew hrow0, zero_pow (by norm_num)]
        symm
        exact Matrix.det_eq_zero_of_row_eq_zero (0, 0) hrow0
      · push Not at hrow0
        rcases hrow0 with ⟨z₀, hz₀⟩
        have hz₀_ne : z₀ ≠ (0, 0) := fun h => hz₀ (by rw [h, hskew.2])
        -- Step 1: swap `(0, 1)` and `z₀` so `A₁ (0, 0) (0, 1) ≠ 0`.
        let τ := Equiv.swap ((0 : Fin (m + 1)), (1 : Fin 2)) z₀
        let A₁ := A.submatrix τ τ
        have hskew₁ : IsSkew A₁ := ⟨fun x y => hskew.1 _ _, fun x => hskew.2 _⟩
        have hpf₁ : (pfaffian (m + 1) A₁) ^ 2 = (pfaffian (m + 1) A) ^ 2 := by
          rw [pfaffian_submatrix_perm]
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
        have hdet₁ : A₁.det = A.det := by
          rw [Matrix.det_submatrix_equiv_self]
        have ha : A₁ (0, 0) (0, 1) ≠ 0 := by
          have hne01 : ((0 : Fin (m + 1)), (0 : Fin 2)) ≠ (0, 1) := fun h =>
            Fin.zero_ne_one (congr_arg Prod.snd h)
          have hτ0 : τ (0, 0) = (0, 0) :=
            Equiv.swap_apply_of_ne_of_ne hne01 hz₀_ne.symm
          simpa [A₁, τ, hτ0] using hz₀
        -- Step 2: eliminate rows/cols `(0, 0)` and `(0, 1)` from all `x ∈ Fin m × Fin 2` via transvections.
        let a := A₁ (0, 0) (0, 1)
        have ha' : a ≠ 0 := ha
        -- Apply transvections for a list `L : List (Fin m × Fin 2)`:
        let elimStep (M : Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) K)
            (x : Fin m × Fin 2) : Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) K :=
          let M' := transvectCong M (shiftPair x) (0, 0) (- a⁻¹ * M (shiftPair x) (0, 1))
          transvectCong M' (shiftPair x) (0, 1) (a⁻¹ * M' (shiftPair x) (0, 0))
        have helim_pres : ∀ M (hM : IsSkew M) (hMa : M (0, 0) (0, 1) = a) (x : Fin m × Fin 2),
            IsSkew (elimStep M x) ∧
            pfaffian (m + 1) (elimStep M x) = pfaffian (m + 1) M ∧
            (elimStep M x).det = M.det ∧
            (elimStep M x) (0, 0) (0, 1) = a ∧
            (elimStep M x) (0, 0) (shiftPair x) = 0 ∧
            (elimStep M x) (0, 1) (shiftPair x) = 0 ∧
            (∀ y : Fin m × Fin 2, y ≠ x →
              (elimStep M x) (0, 0) (shiftPair y) = M (0, 0) (shiftPair y) ∧
              (elimStep M x) (0, 1) (shiftPair y) = M (0, 1) (shiftPair y)) := by
          intro M hM hMa x
          have hne0 : shiftPair x ≠ (0, 0) := fun h => Fin.succ_ne_zero x.1 (congr_arg Prod.fst h)
          have hne1 : shiftPair x ≠ (0, 1) := fun h => Fin.succ_ne_zero x.1 (congr_arg Prod.fst h)
          let M' := transvectCong M (shiftPair x) (0, 0) (- a⁻¹ * M (shiftPair x) (0, 1))
          have hM' : IsSkew M' := isSkew_transvectCong hM _ _ _
          have hM'a : M' (0, 0) (0, 1) = a := by
            simp [M', transvectCong, hne0.symm, hne1.symm, hMa]
          have hM'x1 : M' (shiftPair x) (0, 1) = 0 := by
            simp only [M', transvectCong, ↓reduceIte, hne1.symm, add_zero, hMa]
            field_simp [ha']
            ring
          have hM'x0 : M' (shiftPair x) (0, 0) = M (shiftPair x) (0, 0) := by
            simp [M', transvectCong, hne0.symm, hM.2 (0, 0)]
          refine ⟨isSkew_transvectCong hM' _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [pfaffian_transvectCong _ hM' hne1, pfaffian_transvectCong _ hM hne0]
          · rw [det_transvectCong hM' hne1, det_transvectCong hM hne0]
          · dsimp only [elimStep]
            simp [transvectCong, hne0.symm, hne1.symm, hMa]
          · dsimp only [elimStep]
            rw [(isSkew_transvectCong hM' _ _ _).1 (shiftPair x) (0, 0)]
            simp only [transvectCong, ↓reduceIte, hne0.symm, add_zero, hM'.1 (0, 0) (0, 1), hM'a,
              hM'x0, hM.2 (0, 0), mul_zero]
            field_simp [ha']
            ring
          · dsimp only [elimStep]
            rw [(isSkew_transvectCong hM' _ _ _).1 (shiftPair x) (0, 1)]
            simp only [transvectCong, ↓reduceIte, hne1.symm, add_zero, hM'x1, hM'.2, mul_zero,
              add_zero, neg_zero]
          · intro y hy
            have hxy : shiftPair y ≠ shiftPair x := shiftPair_injective.ne hy
            dsimp only [elimStep]
            simp [transvectCong, hne0.symm, hne1.symm, hxy]
        -- Fold `elimStep` over `Finset.univ.toList` (all elements of `Fin m × Fin 2`):
        have hex_B : ∃ B : Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) K,
            IsSkew B ∧
            pfaffian (m + 1) B = pfaffian (m + 1) A₁ ∧
            B.det = A₁.det ∧
            (∀ z, z ≠ (0, 1) → B (0, 0) z = 0) ∧
            (∀ z, z ≠ (0, 0) → B (0, 1) z = 0) := by
          have hfold : ∀ (S : Finset (Fin m × Fin 2)),
              ∃ B : Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) K,
                IsSkew B ∧ pfaffian (m + 1) B = pfaffian (m + 1) A₁ ∧ B.det = A₁.det ∧
                B (0, 0) (0, 1) = a ∧
                (∀ y ∈ S, B (0, 0) (shiftPair y) = 0 ∧ B (0, 1) (shiftPair y) = 0) := by
            intro S
            induction S using Finset.induction_on with
            | empty => exact ⟨A₁, hskew₁, rfl, rfl, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
            | insert x S hx ih =>
                rcases ih with ⟨M, hM, hpfM, hdetM, hMa, hMS⟩
                rcases helim_pres M hM hMa x with ⟨hsk', hpf', hdet', ha', h0x, h1x, hoth⟩
                refine ⟨elimStep M x, hsk', hpf'.trans hpfM, hdet'.trans hdetM, ha', fun y hy => ?_⟩
                rcases Finset.mem_insert.mp hy with rfl | hyS
                · exact ⟨h0x, h1x⟩
                · have hne : y ≠ x := fun h => hx (h ▸ hyS)
                  rw [(hoth y hne).1, (hoth y hne).2]
                  exact hMS y hyS
          rcases hfold Finset.univ with ⟨B, hskB, hpfB, hdetB, _, hBall⟩
          refine ⟨B, hskB, hpfB, hdetB, ?_, ?_⟩
          · intro ⟨r, k⟩ hne
            refine Fin.cases ?_ ?_ r hne
            · intro hne'
              rcases fin_two_eq k with rfl | rfl
              · exact hskB.2 (0, 0)
              · exact (hne' rfl).elim
            · intro r' _
              exact (hBall (r', k) (Finset.mem_univ _)).1
          · intro ⟨r, k⟩ hne
            refine Fin.cases ?_ ?_ r hne
            · intro hne'
              rcases fin_two_eq k with rfl | rfl
              · exact (hne' rfl).elim
              · exact hskB.2 (0, 1)
            · intro r' _
              exact (hBall (r', k) (Finset.mem_univ _)).2
        rcases hex_B with ⟨B, hskB, hpfB, hdetB, hB0, hB1⟩
        rw [← hpf₁, ← hdet₁, ← hpfB, ← hdetB]
        rw [pfaffian_block_first m hskB hB0 hB1, det_block_first m hskB hB0 hB1, mul_pow]
        rw [pfaffian_sq_eq_det_field m (tailBlock B) (isSkew_tailBlock hskB)]

/-- `pfaffian A ^ 2 = A.det` for skew-symmetric matrices over ANY commutative `ℚ`-algebra `R`. -/
theorem pfaffian_sq_eq_det {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ)
    (A : Matrix (Fin m × Fin 2) (Fin m × Fin 2) R) (hskew : IsSkew A) :
    (pfaffian m A) ^ 2 = A.det := by
  let P := MvPolynomial ((Fin m × Fin 2) × (Fin m × Fin 2)) ℚ
  let K := FractionRing P
  let Agen : Matrix (Fin m × Fin 2) (Fin m × Fin 2) P := fun x y =>
    (2 : ℚ)⁻¹ • (MvPolynomial.X (x, y) - MvPolynomial.X (y, x))
  have hgen_skew : IsSkew Agen := by
    constructor
    · intro x y; simp [Agen, smul_sub]
    · intro x; simp [Agen]
  let ι : P →ₐ[ℚ] K := IsScalarTower.toAlgHom ℚ P K
  have hK_skew : IsSkew (Agen.map ι) :=
    ⟨fun x y => by simp [hgen_skew.1 x y], fun x => by simp [hgen_skew.2 x]⟩
  have hK := pfaffian_sq_eq_det_field m (Agen.map ι) hK_skew
  have hP : (pfaffian m Agen) ^ 2 = Agen.det := by
    apply IsFractionRing.injective P K
    change ι ((pfaffian m Agen) ^ 2) = ι Agen.det
    rw [map_pow, pfaffian_map, hK]
    exact (RingHom.map_det ι.toRingHom Agen).symm
  let ev : P →ₐ[ℚ] R := MvPolynomial.aeval (fun p : (Fin m × Fin 2) × (Fin m × Fin 2) => A p.1 p.2)
  have hev_mat : Agen.map ev = A := by
    apply Matrix.ext
    intro x y
    change ev (Agen x y) = A x y
    simp only [Agen, map_smul, map_sub, ev]
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, hskew.1 x y, sub_neg_eq_add,
      ← two_smul ℚ, smul_smul]
    norm_num
  have hR := congr_arg ev hP
  rw [map_pow, pfaffian_map, hev_mat] at hR
  rw [hR]
  simpa [hev_mat] using RingHom.map_det ev.toRingHom Agen

/-- If `B = J + ∑ i, var i • U i` has nonzero `Finset.univ` coefficient in `pfaffian M B`,
then there is a perfect matching `e : Fin M × Fin 2 ≃ α` whose pairs land on the supports of `U i`. -/
theorem exists_matching_of_pfaffian_coeff_univ_ne_zero {M : ℕ} {α : Type*}
    (eV : Fin M × Fin 2 ≃ α)
    (J : Matrix α α ℚ) (U : Fin M → Matrix α α ℚ)
    (hne : (pfaffian M (fun x y : Fin M × Fin 2 =>
      SubsetAlg.C (J (eV x) (eV y)) +
        ∑ i : Fin M, U i (eV x) (eV y) • SubsetAlg.var i)).coeff Finset.univ ≠ 0) :
    ∃ e : Fin M × Fin 2 ≃ α, ∀ i : Fin M, U i (e (i, 0)) (e (i, 1)) ≠ 0 := by
  let B : Matrix (Fin M × Fin 2) (Fin M × Fin 2) (SubsetAlg M ℚ) := fun x y =>
    SubsetAlg.C (J (eV x) (eV y)) + ∑ i : Fin M, U i (eV x) (eV y) • SubsetAlg.var i
  change (pfaffian M B).coeff Finset.univ ≠ 0 at hne
  unfold pfaffian at hne
  rw [SubsetAlg.smul_coeff, SubsetAlg.coeff_sum] at hne
  have hsum_ne : ∑ σ : Equiv.Perm (Fin M × Fin 2),
      ((Equiv.Perm.sign σ : ℤ) • ∏ r : Fin M, B (σ (r, 0)) (σ (r, 1))).coeff Finset.univ ≠ 0 :=
    right_ne_zero_of_mul hne
  rcases Finset.exists_ne_zero_of_sum_ne_zero hsum_ne with ⟨σ, _, hσ⟩
  have hprod_ne : (∏ r : Fin M, B (σ (r, 0)) (σ (r, 1))).coeff Finset.univ ≠ 0 := by
    intro h0
    apply hσ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, h0]
  rw [SubsetAlg.prod_linear_coeff_univ
    (fun r => J (eV (σ (r, 0))) (eV (σ (r, 1))))
    (fun r i => U i (eV (σ (r, 0))) (eV (σ (r, 1))))] at hprod_ne
  rcases Finset.exists_ne_zero_of_sum_ne_zero hprod_ne with ⟨π, _, hπ⟩
  refine ⟨(Equiv.prodCongr π.symm (Equiv.refl (Fin 2))).trans (σ.trans eV), fun i => ?_⟩
  have hi := Finset.prod_ne_zero_iff.mp hπ (π.symm i) (Finset.mem_univ _)
  simpa using hi

end BGS
