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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Ring

/-!
# The Polynomial Method and Smolensky's Parity Inapproximability Theorem

This file develops the multilinear polynomial method over an arbitrary field `K` (and in
particular over `ZMod p` for an odd prime `p`) and proves Smolensky's (1987) low-degree
polynomial inapproximability theorem for `PARITY`, which forms the algebraic core of the
circuit lower bound `PARITY ∉ AC⁰[p]`.

## Main Definitions

* `ComplexityTheory.MultilinearPoly K n`: multilinear `n`-variate polynomials over `K`,
  represented by their coefficient function `Finset (Fin n) → K`.
* `ComplexityTheory.MultilinearPoly.IsDegLe d P` and `ComplexityTheory.MultilinearPoly.degree P`:
  degree bounds and exact multilinear degree.
* `ComplexityTheory.MultilinearPoly.eval01` and `ComplexityTheory.MultilinearPoly.evalPM`:
  evaluation on Boolean inputs encoded in `{0, 1}` (`false ↦ 0, true ↦ 1`) and in `{-1, 1}`
  (`false ↦ 1, true ↦ -1`).
* `ComplexityTheory.lowDegSubspace K n d` and `ComplexityTheory.lowDegSubspace01 K n d`:
  the `K`-subspaces of Boolean functions `(Fin n → Bool) → K` spanned by multilinear monomials
  of degree at most `d` in the `{-1, 1}` and `{0, 1}` bases respectively.
* `ComplexityTheory.orFunc K n` and `ComplexityTheory.parityPM K n`: the `n`-bit `OR` and
  `PARITY` functions.

## Main Results

* `ComplexityTheory.eval01_bijective`: over any commutative ring `K`, `eval01` is a bijection
  between `MultilinearPoly K n` and `(Fin n → Bool) → K` (explicit Möbius inversion).
* `ComplexityTheory.evalPM_bijective`: over any field `K` with `(2 : K) ≠ 0`, `evalPM` is a
  bijection between `MultilinearPoly K n` and `(Fin n → Bool) → K` (explicit Fourier inversion).
* `ComplexityTheory.finrank_lowDegSubspace_le`, `ComplexityTheory.finrank_lowDegSubspace_eq`,
  and `ComplexityTheory.finrank_lowDegSubspace01_eq`: exact dimension `∑ k ≤ d, C(n, k)` of the
  space of degree-`≤ d` multilinear functions.
* `ComplexityTheory.orFunc_degree_eq_n`: over any field `K`, `OR_n` has exact `{0, 1}`-degree `n`.
* `ComplexityTheory.parity_degree_eq_n`: over any field `K` with `(2 : K) ≠ 0`, `PARITY_n` has
  exact degree `n` on both `{-1, 1}^n` and `{0, 1}^n`.
* `ComplexityTheory.smolensky_degree_reduction`: if a degree-`≤ d` polynomial agrees with
  `parityPM` on a set `S`, then every function `S → K` extends to a polynomial of degree
  at most `n / 2 + d`.
* `ComplexityTheory.smolensky_parity_inapprox` and `ComplexityTheory.smolensky_parity_inapprox_01`:
  any degree-`≤ d` polynomial over a field `K` with `(2 : K) ≠ 0` agrees with `PARITY_n` on at
  most `∑ k ∈ Finset.range (n / 2 + d + 1), n.choose k` inputs.
* `ComplexityTheory.smolensky_parity_inapprox_zmod_prime`: specialization to `ZMod p` for every
  odd prime `p`.
* `ComplexityTheory.smolensky_error_lower_bound`: quantitative lower bound
  `∑ k ∈ Finset.Ioc (n / 2 + d) n, n.choose k ≤ (Finset.univ \ S).card` on the number of errors.

*References:*
* Roman Smolensky. *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*. In Proceedings of the 19th Annual ACM Symposium on Theory of Computing (STOC 1987),
  pp. 77–82.
* Sanjeev Arora and Boaz Barak. *Computational Complexity: A Modern Approach*.
  Cambridge University Press, 2009, Chapter 14.
* Stasys Jukna. *Boolean Function Complexity: Advances and Frontiers*.
  Springer, 2012, Chapter 12.
-/

@[expose] public section

namespace ComplexityTheory

section MultilinearPolynomials

/-- An `n`-variate multilinear polynomial over `K`, represented by the coefficient `P S : K`
attached to each monomial indexed by `S : Finset (Fin n)`. -/
abbrev MultilinearPoly (K : Type*) (n : ℕ) : Type _ := Finset (Fin n) → K

/-- A multilinear polynomial has degree at most `d` if every monomial with nonzero coefficient
has cardinality at most `d`. -/
def MultilinearPoly.IsDegLe {K : Type*} [Zero K] {n : ℕ} (d : ℕ) (P : MultilinearPoly K n) :
    Prop :=
  ∀ S : Finset (Fin n), P S ≠ 0 → S.card ≤ d

/-- The multilinear degree of `P : MultilinearPoly K n`, defined as the maximum cardinality of a
monomial with nonzero coefficient (and `0` for the zero polynomial). -/
noncomputable def MultilinearPoly.degree {K : Type*} [Zero K] {n : ℕ}
    (P : MultilinearPoly K n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun S : Finset (Fin n) => P S ≠ 0)).sup Finset.card

lemma MultilinearPoly.isDegLe_iff_degree_le {K : Type*} [Zero K] {n d : ℕ}
    (P : MultilinearPoly K n) : P.IsDegLe d ↔ P.degree ≤ d := by
  classical
  simp only [MultilinearPoly.IsDegLe, MultilinearPoly.degree, Finset.sup_le_iff,
    Finset.mem_filter, Finset.mem_univ, true_and]

lemma MultilinearPoly.degree_le_n {K : Type*} [Zero K] {n : ℕ}
    (P : MultilinearPoly K n) : P.degree ≤ n := by
  rw [← MultilinearPoly.isDegLe_iff_degree_le]
  intro S _
  simpa using Finset.card_le_univ S

lemma MultilinearPoly.le_degree_of_ne_zero {K : Type*} [Zero K] {n : ℕ}
    {P : MultilinearPoly K n} {S : Finset (Fin n)} (hS : P S ≠ 0) :
    S.card ≤ P.degree := by
  have h : P.IsDegLe P.degree := (MultilinearPoly.isDegLe_iff_degree_le P).mpr le_rfl
  exact h S hS

lemma MultilinearPoly.degree_eq_n_of_univ_ne_zero {K : Type*} [Zero K] {n : ℕ}
    {P : MultilinearPoly K n} (h : P Finset.univ ≠ 0) : P.degree = n := by
  apply le_antisymm (MultilinearPoly.degree_le_n P)
  have hle := MultilinearPoly.le_degree_of_ne_zero h
  simpa using hle

lemma MultilinearPoly.IsDegLe.mono {K : Type*} [Zero K] {n d₁ d₂ : ℕ}
    {P : MultilinearPoly K n} (hd : d₁ ≤ d₂) (hP : P.IsDegLe d₁) : P.IsDegLe d₂ :=
  fun S hS => (hP S hS).trans hd

lemma MultilinearPoly.isDegLe_zero {K : Type*} [Zero K] {n d : ℕ} :
    MultilinearPoly.IsDegLe d (0 : MultilinearPoly K n) := by
  intro S hS
  exact absurd rfl hS

lemma MultilinearPoly.IsDegLe.add {K : Type*} [AddZeroClass K] {n d : ℕ}
    {P Q : MultilinearPoly K n} (hP : P.IsDegLe d) (hQ : Q.IsDegLe d) :
    MultilinearPoly.IsDegLe d (P + Q) := by
  intro S hS
  by_cases hPS : P S = 0
  · apply hQ S
    intro hQS
    apply hS
    change P S + Q S = 0
    simp [hPS, hQS]
  · exact hP S hPS

lemma MultilinearPoly.IsDegLe.neg {K : Type*} [AddGroup K] {n d : ℕ}
    {P : MultilinearPoly K n} (hP : P.IsDegLe d) :
    MultilinearPoly.IsDegLe d (-P) := by
  intro S hS
  apply hP S
  intro hPS
  apply hS
  change -P S = 0
  simp [hPS]

lemma MultilinearPoly.IsDegLe.sub {K : Type*} [AddGroup K] {n d : ℕ}
    {P Q : MultilinearPoly K n} (hP : P.IsDegLe d) (hQ : Q.IsDegLe d) :
    MultilinearPoly.IsDegLe d (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg

lemma MultilinearPoly.IsDegLe.smul {K : Type*} [MonoidWithZero K] {n d : ℕ}
    (c : K) {P : MultilinearPoly K n} (hP : P.IsDegLe d) :
    MultilinearPoly.IsDegLe d (c • P) := by
  intro S hS
  apply hP S
  intro hPS
  apply hS
  change c * P S = 0
  simp [hPS]

lemma MultilinearPoly.IsDegLe.sum {K : Type*} [AddCommMonoid K] {n d : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MultilinearPoly K n)
    (hf : ∀ i ∈ s, (f i).IsDegLe d) :
    MultilinearPoly.IsDegLe d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using MultilinearPoly.isDegLe_zero (K := K) (n := n) (d := d)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma MultilinearPoly.isDegLe_single {K : Type*} [Zero K] {n d : ℕ}
    (S : Finset (Fin n)) (c : K) (hS : S.card ≤ d) :
    MultilinearPoly.IsDegLe d (Pi.single S c : MultilinearPoly K n) := by
  intro T hT
  by_cases hTS : T = S
  · subst hTS; exact hS
  · exfalso
    exact hT (Pi.single_eq_of_ne (M := fun _ => K) hTS c)

end MultilinearPolynomials

section EvaluationAndMonomials

/-- Encoding of a Boolean bit into `{0, 1} ⊆ K`: `false ↦ 0`, `true ↦ 1`. -/
def bit01 (K : Type*) [Zero K] [One K] (b : Bool) : K :=
  if b then 1 else 0

/-- Encoding of a Boolean bit into `{-1, 1} ⊆ K`: `false ↦ 1`, `true ↦ -1`. -/
def bitPM (K : Type*) [One K] [Neg K] (b : Bool) : K :=
  if b then (-1 : K) else 1

@[simp] lemma bit01_false (K : Type*) [Zero K] [One K] : bit01 K false = 0 := rfl
@[simp] lemma bit01_true (K : Type*) [Zero K] [One K] : bit01 K true = 1 := rfl
@[simp] lemma bitPM_false (K : Type*) [One K] [Neg K] : bitPM K false = 1 := rfl
@[simp] lemma bitPM_true (K : Type*) [One K] [Neg K] : bitPM K true = -1 := rfl

lemma bitPM_mul_self {K : Type*} [Ring K] (b : Bool) :
    bitPM K b * bitPM K b = 1 := by
  cases b <;> simp

lemma bitPM_eq_one_sub_two_mul_bit01 {K : Type*} [Ring K] (b : Bool) :
    bitPM K b = 1 - 2 * bit01 K b := by
  cases b
  · simp
  · simp only [bitPM_true, bit01_true, mul_one]
    rw [← one_add_one_eq_two, sub_add_eq_sub_sub, sub_self, zero_sub]

lemma bit01_eq_inv_two_mul_one_sub_bitPM {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (b : Bool) :
    bit01 K b = (2 : K)⁻¹ * (1 - bitPM K b) := by
  cases b
  · simp
  · simp only [bit01_true, bitPM_true, sub_neg_eq_add]
    have h11 : (1 : K) + 1 = 2 := one_add_one_eq_two
    rw [h11, inv_mul_cancel₀ h2]

/-- The `{0, 1}`-monomial function `x ↦ ∏ i ∈ S, bit01 K (x i)`. -/
def monomial01 (K : Type*) [CommSemiring K] {n : ℕ} (S : Finset (Fin n))
    (x : Fin n → Bool) : K :=
  ∏ i ∈ S, bit01 K (x i)

/-- The `{-1, 1}`-monomial (Fourier character) `x ↦ ∏ i ∈ S, bitPM K (x i)`. -/
def monomialPM (K : Type*) [CommRing K] {n : ℕ} (S : Finset (Fin n))
    (x : Fin n → Bool) : K :=
  ∏ i ∈ S, bitPM K (x i)

/-- Evaluate a multilinear polynomial on `{0, 1}`-encoded Boolean inputs. -/
def MultilinearPoly.eval01 {K : Type*} [CommSemiring K] {n : ℕ}
    (P : MultilinearPoly K n) (x : Fin n → Bool) : K :=
  ∑ S : Finset (Fin n), P S * monomial01 K S x

/-- Evaluate a multilinear polynomial on `{-1, 1}`-encoded Boolean inputs
(`false ↦ 1`, `true ↦ -1`). -/
def MultilinearPoly.evalPM {K : Type*} [CommRing K] {n : ℕ}
    (P : MultilinearPoly K n) (x : Fin n → Bool) : K :=
  ∑ S : Finset (Fin n), P S * monomialPM K S x

lemma MultilinearPoly.eval01_zero {K : Type*} [CommSemiring K] {n : ℕ} (x : Fin n → Bool) :
    (0 : MultilinearPoly K n).eval01 x = 0 := by
  simp [MultilinearPoly.eval01]

lemma MultilinearPoly.eval01_add {K : Type*} [CommSemiring K] {n : ℕ}
    (P Q : MultilinearPoly K n) (x : Fin n → Bool) :
    (P + Q).eval01 x = P.eval01 x + Q.eval01 x := by
  simp [MultilinearPoly.eval01, add_mul, Finset.sum_add_distrib]

lemma MultilinearPoly.eval01_smul {K : Type*} [CommSemiring K] {n : ℕ}
    (c : K) (P : MultilinearPoly K n) (x : Fin n → Bool) :
    (c • P).eval01 x = c * P.eval01 x := by
  simp [MultilinearPoly.eval01, Finset.mul_sum, mul_assoc]

lemma MultilinearPoly.eval01_single {K : Type*} [CommSemiring K] {n : ℕ}
    (S : Finset (Fin n)) (c : K) (x : Fin n → Bool) :
    MultilinearPoly.eval01 (Pi.single S c) x = c * monomial01 K S x := by
  unfold MultilinearPoly.eval01
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS
    simp [Pi.single_eq_of_ne hTS]
  · intro hS
    exact absurd (Finset.mem_univ S) hS

lemma MultilinearPoly.evalPM_zero {K : Type*} [CommRing K] {n : ℕ} (x : Fin n → Bool) :
    (0 : MultilinearPoly K n).evalPM x = 0 := by
  simp [MultilinearPoly.evalPM]

lemma MultilinearPoly.evalPM_add {K : Type*} [CommRing K] {n : ℕ}
    (P Q : MultilinearPoly K n) (x : Fin n → Bool) :
    (P + Q).evalPM x = P.evalPM x + Q.evalPM x := by
  simp [MultilinearPoly.evalPM, add_mul, Finset.sum_add_distrib]

lemma MultilinearPoly.evalPM_smul {K : Type*} [CommRing K] {n : ℕ}
    (c : K) (P : MultilinearPoly K n) (x : Fin n → Bool) :
    (c • P).evalPM x = c * P.evalPM x := by
  simp [MultilinearPoly.evalPM, Finset.mul_sum, mul_assoc]

lemma MultilinearPoly.evalPM_sum {K : Type*} [CommRing K] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MultilinearPoly K n) (x : Fin n → Bool) :
    (∑ i ∈ s, f i).evalPM x = ∑ i ∈ s, (f i).evalPM x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MultilinearPoly.evalPM_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, MultilinearPoly.evalPM_add, ih, Finset.sum_insert ha]

lemma MultilinearPoly.evalPM_single {K : Type*} [CommRing K] {n : ℕ}
    (S : Finset (Fin n)) (c : K) (x : Fin n → Bool) :
    MultilinearPoly.evalPM (Pi.single S c) x = c * monomialPM K S x := by
  unfold MultilinearPoly.evalPM
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS
    simp [Pi.single_eq_of_ne hTS]
  · intro hS
    exact absurd (Finset.mem_univ S) hS

/-- Support set `{i | x i = true}` of a Boolean vector `x : Fin n → Bool`. -/
def supportSet {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

/-- Indicator Boolean vector of a finset `A : Finset (Fin n)`. -/
def boolOfFinset {n : ℕ} (A : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ A)

@[simp] lemma supportSet_boolOfFinset {n : ℕ} (A : Finset (Fin n)) :
    supportSet (boolOfFinset A) = A := by
  ext i
  simp [supportSet, boolOfFinset]

@[simp] lemma boolOfFinset_supportSet {n : ℕ} (x : Fin n → Bool) :
    boolOfFinset (supportSet x) = x := by
  funext i
  simp [supportSet, boolOfFinset]

lemma monomial01_eq_ite {K : Type*} [CommSemiring K] {n : ℕ}
    (S : Finset (Fin n)) (x : Fin n → Bool) :
    monomial01 K S x = if S ⊆ supportSet x then 1 else 0 := by
  unfold monomial01
  split_ifs with h
  · apply Finset.prod_eq_one
    intro i hi
    have hmem : i ∈ supportSet x := h hi
    simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    simp [bit01, hmem]
  · rw [Finset.not_subset] at h
    rcases h with ⟨i, hiS, hiNot⟩
    simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiNot
    have hfalse : x i = false := Bool.eq_false_iff.mpr hiNot
    exact Finset.prod_eq_zero hiS (by simp [bit01, hfalse])

lemma eval01_eq_sum_powerset {K : Type*} [CommSemiring K] {n : ℕ}
    (P : MultilinearPoly K n) (x : Fin n → Bool) :
    P.eval01 x = ∑ S ∈ (supportSet x).powerset, P S := by
  unfold MultilinearPoly.eval01
  simp_rw [monomial01_eq_ite, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp

private lemma sum_powerset_neg_one_pow {K : Type*} [CommRing K] {α : Type*} [DecidableEq α]
    (D : Finset α) :
    ∑ R ∈ D.powerset, (-1 : K) ^ R.card = if D = ∅ then 1 else 0 := by
  have h := Finset.prod_one_add (s := D) (f := fun _ : α => (-1 : K))
  have h1 : ∏ _a ∈ D, (1 + (-1 : K)) = if D = ∅ then 1 else 0 := by
    simp only [add_neg_cancel, Finset.prod_const]
    by_cases hD : D = ∅
    · subst hD; simp
    · have hpos : D.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hD)
      simp [hD, zero_pow hpos]
  rw [h1] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro R _
  simp

/-- Explicit Möbius inverse of `eval01` over any commutative ring `K`. -/
def mobiusCoeff01 {K : Type*} [CommRing K] {n : ℕ}
    (f : (Fin n → Bool) → K) : MultilinearPoly K n :=
  fun S => ∑ T ∈ S.powerset, (-1 : K) ^ (S.card - T.card) * f (boolOfFinset T)

lemma eval01_mobiusCoeff01 {K : Type*} [CommRing K] {n : ℕ}
    (f : (Fin n → Bool) → K) : (mobiusCoeff01 f).eval01 = f := by
  funext x
  rw [eval01_eq_sum_powerset]
  set A := supportSet x
  have hx : boolOfFinset A = x := boolOfFinset_supportSet x
  unfold mobiusCoeff01
  -- Rewrite inner sum over `T ⊆ S` as a sum over `T ∈ A.powerset` with indicator `T ⊆ S`
  have hinner : ∀ S ∈ A.powerset,
      ∑ T ∈ S.powerset, (-1 : K) ^ (S.card - T.card) * f (boolOfFinset T) =
      ∑ T ∈ A.powerset,
        if T ⊆ S then (-1 : K) ^ (S.card - T.card) * f (boolOfFinset T) else 0 := by
    intro S hSA
    have hSA' : S ⊆ A := Finset.mem_powerset.mp hSA
    rw [← Finset.sum_filter]
    congr 1
    ext T
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hTS => ⟨hTS.trans hSA', hTS⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have houter : ∀ T ∈ A.powerset,
      (∑ S ∈ A.powerset,
        if T ⊆ S then (-1 : K) ^ (S.card - T.card) * f (boolOfFinset T) else 0) =
      if T = A then f (boolOfFinset A) else 0 := by
    intro T hTA
    have hTA' : T ⊆ A := Finset.mem_powerset.mp hTA
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hbij :
        ∑ S ∈ A.powerset.filter (fun S => T ⊆ S), (-1 : K) ^ (S.card - T.card) =
        ∑ R ∈ (A \ T).powerset, (-1 : K) ^ R.card := by
      refine Finset.sum_bij (fun S _ => S \ T) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
        exact Finset.sdiff_subset_sdiff hS.1 le_rfl
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
        have h1 : S₁ = (S₁ \ T) ∪ T := (Finset.sdiff_union_of_subset hS₁.2).symm
        have h2 : S₂ = (S₂ \ T) ∪ T := (Finset.sdiff_union_of_subset hS₂.2).symm
        rw [h1, h2, heq]
      · intro R hR
        simp only [Finset.mem_powerset] at hR
        refine ⟨R ∪ T, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hTA', Finset.subset_union_right⟩
        · have hdisj : Disjoint R T :=
            Finset.disjoint_of_subset_left hR Finset.sdiff_disjoint
          exact Finset.union_sdiff_cancel_right hdisj
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [Finset.card_sdiff_of_subset hS.2]
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : A \ T = ∅ ↔ T = A := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm hTA' h, fun h => h ▸ le_rfl⟩
    by_cases hT : T = A
    · subst hT; simp
    · have hne : A \ T ≠ ∅ := mt hiff.mp hT
      simp [hT, hne]
  rw [Finset.sum_congr rfl houter]
  simp [hx]

lemma mobiusCoeff01_eval01 {K : Type*} [CommRing K] {n : ℕ}
    (P : MultilinearPoly K n) : mobiusCoeff01 P.eval01 = P := by
  funext S
  unfold mobiusCoeff01
  simp_rw [eval01_eq_sum_powerset, supportSet_boolOfFinset, Finset.mul_sum]
  have hinner : ∀ T ∈ S.powerset,
      ∑ U ∈ T.powerset, (-1 : K) ^ (S.card - T.card) * P U =
      ∑ U ∈ S.powerset,
        if U ⊆ T then (-1 : K) ^ (S.card - T.card) * P U else 0 := by
    intro T hTS
    have hTS' : T ⊆ S := Finset.mem_powerset.mp hTS
    rw [← Finset.sum_filter]
    congr 1
    ext U
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hUT => ⟨hUT.trans hTS', hUT⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have houter : ∀ U ∈ S.powerset,
      (∑ T ∈ S.powerset,
        if U ⊆ T then (-1 : K) ^ (S.card - T.card) * P U else 0) =
      if U = S then P S else 0 := by
    intro U hUS
    have hUS' : U ⊆ S := Finset.mem_powerset.mp hUS
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hbij :
        ∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : K) ^ (S.card - T.card) =
        ∑ R ∈ (S \ U).powerset, (-1 : K) ^ R.card := by
      refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        exact Finset.sdiff_subset_sdiff le_rfl hT.2
      · intro T₁ hT₁ T₂ hT₂ heq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
        have h1 : S \ (S \ T₁) = T₁ := Finset.sdiff_sdiff_eq_self hT₁.1
        have h2 : S \ (S \ T₂) = T₂ := Finset.sdiff_sdiff_eq_self hT₂.1
        rw [← h1, ← h2, heq]
      · intro R hR
        simp only [Finset.mem_powerset] at hR
        have hRS : R ⊆ S := hR.trans Finset.sdiff_subset
        refine ⟨S \ R, ?_, Finset.sdiff_sdiff_eq_self hRS⟩
        simp only [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro i hiU
        rw [Finset.mem_sdiff]
        refine ⟨hUS' hiU, ?_⟩
        intro hiR
        exact (Finset.mem_sdiff.mp (hR hiR)).2 hiU
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT
        rw [Finset.card_sdiff_of_subset hT.1]
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : S \ U = ∅ ↔ U = S := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm hUS' h, fun h => h ▸ le_rfl⟩
    by_cases hU : U = S
    · subst hU; simp
    · have hne : S \ U ≠ ∅ := mt hiff.mp hU
      simp [hU, hne]
  rw [Finset.sum_congr rfl houter]
  simp

/-- **Exact Multilinear Uniqueness and Basis on `{0, 1}`**: over any commutative ring `K`
(in particular, over any field `K` of any characteristic), evaluation on `{0, 1}^n` is a
bijection `MultilinearPoly K n → ((Fin n → Bool) → K)`. -/
theorem eval01_bijective (K : Type*) [CommRing K] (n : ℕ) :
    Function.Bijective (MultilinearPoly.eval01 (K := K) (n := n)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨mobiusCoeff01, mobiusCoeff01_eval01, eval01_mobiusCoeff01⟩

theorem eval01_injective (K : Type*) [CommRing K] (n : ℕ) :
    Function.Injective (MultilinearPoly.eval01 (K := K) (n := n)) :=
  (eval01_bijective K n).1

theorem eval01_surjective (K : Type*) [CommRing K] (n : ℕ) :
    Function.Surjective (MultilinearPoly.eval01 (K := K) (n := n)) :=
  (eval01_bijective K n).2

/-- The `{-1, 1}` monomials multiply via symmetric difference of index sets. -/
lemma monomialPM_mul {K : Type*} [CommRing K] {n : ℕ}
    (S T : Finset (Fin n)) (x : Fin n → Bool) :
    monomialPM K S x * monomialPM K T x = monomialPM K (symmDiff S T) x := by
  unfold monomialPM
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by
    rw [Finset.inter_comm]
    exact (Finset.sdiff_union_inter T S).symm
  have hST : symmDiff S T = (S \ T) ∪ (T \ S) := by
    ext i
    simp [Finset.mem_symmDiff]
  have hd1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hd2 : Disjoint (T \ S) (S ∩ T) := by
    rw [Finset.inter_comm]
    exact Finset.disjoint_sdiff_inter T S
  have hd3 : Disjoint (S \ T) (T \ S) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_sdiff.mp hi1).2 (Finset.mem_sdiff.mp hi2).1
  conv_lhs => arg 1; rw [hS]
  conv_lhs => arg 2; rw [hT]
  rw [Finset.prod_union hd1, Finset.prod_union hd2, hST, Finset.prod_union hd3]
  have hsq : (∏ i ∈ S ∩ T, bitPM K (x i)) * (∏ i ∈ S ∩ T, bitPM K (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => bitPM_mul_self (x i))
  calc
    (∏ i ∈ S \ T, bitPM K (x i)) * (∏ i ∈ S ∩ T, bitPM K (x i)) *
        ((∏ i ∈ T \ S, bitPM K (x i)) * (∏ i ∈ S ∩ T, bitPM K (x i)))
      = (∏ i ∈ S \ T, bitPM K (x i)) * (∏ i ∈ T \ S, bitPM K (x i)) *
          ((∏ i ∈ S ∩ T, bitPM K (x i)) * (∏ i ∈ S ∩ T, bitPM K (x i))) := by ring
    _ = (∏ i ∈ S \ T, bitPM K (x i)) * (∏ i ∈ T \ S, bitPM K (x i)) := by rw [hsq, mul_one]

/-- Sum of a `{-1, 1}` Fourier character over the Boolean hypercube `{0, 1}^n`. -/
lemma sum_monomialPM {K : Type*} [CommRing K] {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Fin n → Bool, monomialPM K S x = if S = ∅ then (2 : K) ^ n else 0 := by
  have hrew : ∀ x : Fin n → Bool,
      monomialPM K S x = ∏ i : Fin n, (if i ∈ S then bitPM K (x i) else 1) := by
    intro x
    unfold monomialPM
    rw [← Finset.prod_filter]
    congr 1
    ext i
    simp
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun i b => if i ∈ S then bitPM K b else (1 : K))]
  have hfac : ∀ i : Fin n,
      (∑ b : Bool, if i ∈ S then bitPM K b else (1 : K)) = if i ∈ S then 0 else (2 : K) := by
    intro i
    split_ifs with hi
    · simp
    · simp [one_add_one_eq_two]
  simp_rw [hfac]
  by_cases hS : S = ∅
  · subst hS
    simp
  · rw [if_neg hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Orthogonality of `{-1, 1}` Fourier characters. -/
lemma sum_monomialPM_mul {K : Type*} [CommRing K] {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Fin n → Bool, monomialPM K S x * monomialPM K T x =
      if S = T then (2 : K) ^ n else 0 := by
  simp_rw [monomialPM_mul, sum_monomialPM]
  by_cases h : S = T
  · subst h; simp
  · have hne : symmDiff S T ≠ ∅ := by
      intro hemp
      exact h (symmDiff_eq_bot.mp hemp)
    simp [h, hne]

/-- Dual orthogonality of `{-1, 1}` Fourier characters summed over all subsets `S`. -/
lemma sum_monomialPM_dual {K : Type*} [CommRing K] {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), monomialPM K S x * monomialPM K S y =
      if x = y then (2 : K) ^ n else 0 := by
  have hmul : ∀ S : Finset (Fin n),
      monomialPM K S x * monomialPM K S y = ∏ i ∈ S, (bitPM K (x i) * bitPM K (y i)) := by
    intro S
    unfold monomialPM
    rw [← Finset.prod_mul_distrib]
  simp_rw [hmul]
  have hprod := Finset.prod_one_add (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => bitPM K (x i) * bitPM K (y i))
  have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
    ext S; simp
  rw [hpow] at hprod
  rw [← hprod]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, bitPM_mul_self, one_add_one_eq_two, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · rw [if_neg hxy]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hxi : x i <;> cases hyi : y i <;> simp_all

/-- Explicit Fourier transform inverse of `evalPM` over a field `K` with `(2 : K) ≠ 0`. -/
noncomputable def fourierCoeff {K : Type*} [Field K] {n : ℕ}
    (f : (Fin n → Bool) → K) : MultilinearPoly K n :=
  fun S => ((2 : K) ^ n)⁻¹ * ∑ x : Fin n → Bool, f x * monomialPM K S x

lemma fourierCoeff_evalPM {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (P : MultilinearPoly K n) : fourierCoeff P.evalPM = P := by
  funext S
  unfold fourierCoeff MultilinearPoly.evalPM
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_monomialPM_mul]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2n : (2 : K) ^ n ≠ 0 := pow_ne_zero n h2
  rw [← mul_assoc, mul_comm ((2 : K) ^ n)⁻¹, mul_assoc, inv_mul_cancel₀ h2n, mul_one]

lemma evalPM_fourierCoeff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (f : (Fin n → Bool) → K) : (fourierCoeff f).evalPM = f := by
  funext x
  unfold MultilinearPoly.evalPM fourierCoeff
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_monomialPM_dual]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2n : (2 : K) ^ n ≠ 0 := pow_ne_zero n h2
  rw [← mul_assoc, mul_comm ((2 : K) ^ n)⁻¹, mul_assoc, inv_mul_cancel₀ h2n, mul_one]

/-- **Exact Multilinear Uniqueness and Basis on `{-1, 1}`**: over any field `K` with
`(2 : K) ≠ 0` (including `ZMod p` for every odd prime `p`), `evalPM` is a bijection
`MultilinearPoly K n → ((Fin n → Bool) → K)`. -/
theorem evalPM_bijective (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) :
    Function.Bijective (MultilinearPoly.evalPM (K := K) (n := n)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fourierCoeff, fourierCoeff_evalPM h2, evalPM_fourierCoeff h2⟩

theorem evalPM_injective (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) :
    Function.Injective (MultilinearPoly.evalPM (K := K) (n := n)) :=
  (evalPM_bijective K h2 n).1

theorem evalPM_surjective (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) :
    Function.Surjective (MultilinearPoly.evalPM (K := K) (n := n)) :=
  (evalPM_bijective K h2 n).2

end EvaluationAndMonomials

section BasisChange

/-- Expansion of a `{-1, 1}` monomial in the `{0, 1}` monomial basis via `y_i = 1 - 2 x_i`. -/
lemma monomialPM_eq_sum_monomial01 {K : Type*} [CommRing K] {n : ℕ}
    (S : Finset (Fin n)) (x : Fin n → Bool) :
    monomialPM K S x = ∑ T ∈ S.powerset, (-2 : K) ^ T.card * monomial01 K T x := by
  unfold monomialPM
  have hbit : ∀ i ∈ S, bitPM K (x i) = 1 + (-2 : K) * bit01 K (x i) := by
    intro i _
    rw [bitPM_eq_one_sub_two_mul_bit01]
    ring
  rw [Finset.prod_congr rfl hbit, Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  rfl

/-- Expansion of a `{0, 1}` monomial in the `{-1, 1}` monomial basis via
`x_i = 2⁻¹ * (1 - y_i)`. -/
lemma monomial01_eq_sum_monomialPM {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (S : Finset (Fin n)) (x : Fin n → Bool) :
    monomial01 K S x =
      ((2 : K)⁻¹) ^ S.card * ∑ T ∈ S.powerset, (-1 : K) ^ T.card * monomialPM K T x := by
  unfold monomial01
  have hbit : ∀ i ∈ S, bit01 K (x i) = (2 : K)⁻¹ * (1 + (-1 : K) * bitPM K (x i)) := by
    intro i _
    rw [bit01_eq_inv_two_mul_one_sub_bitPM h2]
    ring
  rw [Finset.prod_congr rfl hbit, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_one_add]
  congr 1
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  rfl

/-- Convert a polynomial in the `{-1, 1}` basis to an equal function in the `{0, 1}` basis
without increasing degree. -/
def MultilinearPoly.toPoly01 {K : Type*} [CommRing K] {n : ℕ}
    (P : MultilinearPoly K n) : MultilinearPoly K n :=
  fun T => ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => T ⊆ S),
    P S * (-2 : K) ^ T.card

lemma MultilinearPoly.toPoly01_eval01 {K : Type*} [CommRing K] {n : ℕ}
    (P : MultilinearPoly K n) (x : Fin n → Bool) :
    P.toPoly01.eval01 x = P.evalPM x := by
  unfold MultilinearPoly.eval01 MultilinearPoly.toPoly01 MultilinearPoly.evalPM
  simp_rw [monomialPM_eq_sum_monomial01, Finset.mul_sum, Finset.sum_mul]
  have hleft :
      ∑ T : Finset (Fin n),
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => T ⊆ S),
          P S * (-2 : K) ^ T.card * monomial01 K T x =
      ∑ T : Finset (Fin n), ∑ S : Finset (Fin n),
        if T ⊆ S then P S * (-2 : K) ^ T.card * monomial01 K T x else 0 := by
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.sum_filter]
  have hright :
      ∑ S : Finset (Fin n), ∑ T ∈ S.powerset,
          P S * ((-2 : K) ^ T.card * monomial01 K T x) =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        if T ⊆ S then P S * (-2 : K) ^ T.card * monomial01 K T x else 0 := by
    apply Finset.sum_congr rfl
    intro S _
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T ⊆ S) = S.powerset := by
      ext T; simp
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro T _
    ring
  rw [hleft, Finset.sum_comm, hright]

lemma MultilinearPoly.toPoly01_isDegLe {K : Type*} [CommRing K] {n d : ℕ}
    {P : MultilinearPoly K n} (hP : P.IsDegLe d) : P.toPoly01.IsDegLe d := by
  intro T hT
  unfold MultilinearPoly.toPoly01 at hT
  by_contra hTd
  apply hT
  apply Finset.sum_eq_zero
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have hPS : P S = 0 := by
    by_contra hne
    have hle : T.card ≤ d := (Finset.card_le_card hS).trans (hP S hne)
    exact hTd hle
  simp [hPS]

/-- Convert a polynomial in the `{0, 1}` basis to an equal function in the `{-1, 1}` basis
without increasing degree (valid over any field `K` with `(2 : K) ≠ 0`). -/
noncomputable def MultilinearPoly.toPolyPM {K : Type*} [Field K] {n : ℕ}
    (P : MultilinearPoly K n) : MultilinearPoly K n :=
  fun T => ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => T ⊆ S),
    P S * ((2 : K)⁻¹) ^ S.card * (-1 : K) ^ T.card

lemma MultilinearPoly.toPolyPM_evalPM {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (P : MultilinearPoly K n) (x : Fin n → Bool) :
    P.toPolyPM.evalPM x = P.eval01 x := by
  unfold MultilinearPoly.evalPM MultilinearPoly.toPolyPM MultilinearPoly.eval01
  simp_rw [monomial01_eq_sum_monomialPM h2, Finset.mul_sum, Finset.sum_mul]
  have hleft :
      ∑ T : Finset (Fin n),
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => T ⊆ S),
          P S * ((2 : K)⁻¹) ^ S.card * (-1 : K) ^ T.card * monomialPM K T x =
      ∑ T : Finset (Fin n), ∑ S : Finset (Fin n),
        if T ⊆ S then
          P S * ((2 : K)⁻¹) ^ S.card * (-1 : K) ^ T.card * monomialPM K T x
        else 0 := by
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.sum_filter]
  have hright :
      ∑ S : Finset (Fin n), ∑ T ∈ S.powerset,
          P S * (((2 : K)⁻¹) ^ S.card * ((-1 : K) ^ T.card * monomialPM K T x)) =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        if T ⊆ S then
          P S * ((2 : K)⁻¹) ^ S.card * (-1 : K) ^ T.card * monomialPM K T x
        else 0 := by
    apply Finset.sum_congr rfl
    intro S _
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T ⊆ S) = S.powerset := by
      ext T; simp
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro T _
    ring
  rw [hleft, Finset.sum_comm, hright]

lemma MultilinearPoly.toPolyPM_isDegLe {K : Type*} [Field K] {n d : ℕ}
    {P : MultilinearPoly K n} (hP : P.IsDegLe d) : P.toPolyPM.IsDegLe d := by
  intro T hT
  unfold MultilinearPoly.toPolyPM at hT
  by_contra hTd
  apply hT
  apply Finset.sum_eq_zero
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have hPS : P S = 0 := by
    by_contra hne
    have hle : T.card ≤ d := (Finset.card_le_card hS).trans (hP S hne)
    exact hTd hle
  simp [hPS]

end BasisChange

section LowDegreeSubspace

/-- The finset of monomial index sets `S ⊆ Fin n` of cardinality at most `d`. -/
def lowDegMonomials (n d : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)

lemma card_lowDegMonomials (n d : ℕ) :
    (lowDegMonomials n d).card = ∑ k ∈ Finset.range (d + 1), n.choose k := by
  have hbi : lowDegMonomials n d =
      (Finset.range (d + 1)).biUnion
        (fun k => (Finset.univ : Finset (Fin n)).powersetCard k) := by
    ext S
    simp only [lowDegMonomials, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hS
      exact ⟨S.card, Nat.lt_succ_of_le hS, rfl⟩
    · rintro ⟨k, hk, hcard⟩
      omega
  rw [hbi, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hi hj
    simp only [Finset.mem_powersetCard] at hi hj
    exact hij (hi.2.symm.trans hj.2)

/-- The `K`-subspace of `(Fin n → Bool) → K` spanned by `{-1, 1}` monomials of degree `≤ d`. -/
def lowDegSubspace (K : Type*) [Field K] (n d : ℕ) :
    Submodule K ((Fin n → Bool) → K) :=
  Submodule.span K (Set.range (fun S : lowDegMonomials n d => monomialPM K S.1))

/-- The `K`-subspace of `(Fin n → Bool) → K` spanned by `{0, 1}` monomials of degree `≤ d`. -/
def lowDegSubspace01 (K : Type*) [Field K] (n d : ℕ) :
    Submodule K ((Fin n → Bool) → K) :=
  Submodule.span K (Set.range (fun S : lowDegMonomials n d => monomial01 K S.1))

lemma mem_lowDegSubspace_iff {K : Type*} [Field K] {n d : ℕ}
    (f : (Fin n → Bool) → K) :
    f ∈ lowDegSubspace K n d ↔ ∃ P : MultilinearPoly K n, P.IsDegLe d ∧ P.evalPM = f := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨⟨S, hS⟩, rfl⟩
      simp only [lowDegMonomials, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨Pi.single S 1, MultilinearPoly.isDegLe_single S 1 hS, ?_⟩
      funext x
      rw [MultilinearPoly.evalPM_single, one_mul]
    · exact ⟨0, MultilinearPoly.isDegLe_zero, funext MultilinearPoly.evalPM_zero⟩
    · rintro _ _ _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
      exact ⟨P + Q, hP.add hQ, funext (MultilinearPoly.evalPM_add P Q)⟩
    · rintro c _ _ ⟨P, hP, rfl⟩
      exact ⟨c • P, hP.smul c, funext (MultilinearPoly.evalPM_smul c P)⟩
  · rintro ⟨P, hP, rfl⟩
    have hsum : P.evalPM = ∑ S ∈ lowDegMonomials n d, P S • monomialPM K S := by
      funext x
      simp only [MultilinearPoly.evalPM, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro S _ hSnot
      have hgt : ¬ S.card ≤ d := by
        simpa [lowDegMonomials] using hSnot
      have hPS : P S = 0 := by
        by_contra hne
        exact hgt (hP S hne)
      simp [hPS]
    rw [hsum]
    refine Submodule.sum_mem _ ?_
    intro S hS
    refine Submodule.smul_mem _ (P S) ?_
    exact Submodule.subset_span ⟨⟨S, hS⟩, rfl⟩

lemma mem_lowDegSubspace01_iff {K : Type*} [Field K] {n d : ℕ}
    (f : (Fin n → Bool) → K) :
    f ∈ lowDegSubspace01 K n d ↔ ∃ P : MultilinearPoly K n, P.IsDegLe d ∧ P.eval01 = f := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨⟨S, hS⟩, rfl⟩
      simp only [lowDegMonomials, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨Pi.single S 1, MultilinearPoly.isDegLe_single S 1 hS, ?_⟩
      funext x
      rw [MultilinearPoly.eval01_single, one_mul]
    · exact ⟨0, MultilinearPoly.isDegLe_zero, funext MultilinearPoly.eval01_zero⟩
    · rintro _ _ _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
      exact ⟨P + Q, hP.add hQ, funext (MultilinearPoly.eval01_add P Q)⟩
    · rintro c _ _ ⟨P, hP, rfl⟩
      exact ⟨c • P, hP.smul c, funext (MultilinearPoly.eval01_smul c P)⟩
  · rintro ⟨P, hP, rfl⟩
    have hsum : P.eval01 = ∑ S ∈ lowDegMonomials n d, P S • monomial01 K S := by
      funext x
      simp only [MultilinearPoly.eval01, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro S _ hSnot
      have hgt : ¬ S.card ≤ d := by
        simpa [lowDegMonomials] using hSnot
      have hPS : P S = 0 := by
        by_contra hne
        exact hgt (hP S hne)
      simp [hPS]
    rw [hsum]
    refine Submodule.sum_mem _ ?_
    intro S hS
    refine Submodule.smul_mem _ (P S) ?_
    exact Submodule.subset_span ⟨⟨S, hS⟩, rfl⟩

/-- When `(2 : K) ≠ 0`, the degree-`≤ d` subspaces in the `{-1, 1}` and `{0, 1}` bases coincide. -/
theorem lowDegSubspace_eq_lowDegSubspace01 (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (n d : ℕ) :
    lowDegSubspace K n d = lowDegSubspace01 K n d := by
  ext f
  rw [mem_lowDegSubspace_iff, mem_lowDegSubspace01_iff]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P.toPoly01, MultilinearPoly.toPoly01_isDegLe hP,
      funext (MultilinearPoly.toPoly01_eval01 P)⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P.toPolyPM, MultilinearPoly.toPolyPM_isDegLe hP,
      funext (MultilinearPoly.toPolyPM_evalPM h2 P)⟩

/-- **Dimension Upper Bound for Low-Degree Polynomials**: over any field `K` (of arbitrary
characteristic), `finrank K (lowDegSubspace K n d) ≤ ∑ k ∈ Finset.range (d + 1), n.choose k`. -/
theorem finrank_lowDegSubspace_le (K : Type*) [Field K] (n d : ℕ) :
    Module.finrank K (lowDegSubspace K n d) ≤ ∑ k ∈ Finset.range (d + 1), n.choose k := by
  unfold lowDegSubspace
  calc
    Module.finrank K (Submodule.span K (Set.range (fun S : lowDegMonomials n d =>
        monomialPM K S.1)))
      ≤ Fintype.card (lowDegMonomials n d) := finrank_range_le_card _
    _ = (lowDegMonomials n d).card := Fintype.card_coe _
    _ = ∑ k ∈ Finset.range (d + 1), n.choose k := card_lowDegMonomials n d

/-- Linear independence of the `{0, 1}` monomials of degree `≤ d` over any field `K`. -/
lemma linearIndependent_monomial01 (K : Type*) [Field K] (n d : ℕ) :
    LinearIndependent K (fun S : lowDegMonomials n d => monomial01 K S.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let P : MultilinearPoly K n := fun S =>
    if hS : S ∈ lowDegMonomials n d then g ⟨S, hS⟩ else 0
  have hP0 : P.eval01 = 0 := by
    funext x
    have hgx := congr_fun hg x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgx
    change P.eval01 x = 0
    rw [← hgx]
    unfold MultilinearPoly.eval01
    have hfilt :
        ∑ S : Finset (Fin n), P S * monomial01 K S x =
        ∑ S ∈ lowDegMonomials n d, P S * monomial01 K S x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro S _ hS
      simp [P, hS]
    rw [hfilt, ← Finset.sum_attach (lowDegMonomials n d)]
    apply Finset.sum_congr rfl
    intro S _
    simp [P, S.2]
  have hPzero : P = 0 := eval01_injective K n (hP0.trans (funext MultilinearPoly.eval01_zero).symm)
  intro S
  have hS := congr_fun hPzero S.1
  simpa [P, S.2] using hS

/-- Linear independence of the `{-1, 1}` monomials of degree `≤ d` over any field `K` with
`(2 : K) ≠ 0`. -/
lemma linearIndependent_monomialPM (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (n d : ℕ) :
    LinearIndependent K (fun S : lowDegMonomials n d => monomialPM K S.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let P : MultilinearPoly K n := fun S =>
    if hS : S ∈ lowDegMonomials n d then g ⟨S, hS⟩ else 0
  have hP0 : P.evalPM = 0 := by
    funext x
    have hgx := congr_fun hg x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgx
    change P.evalPM x = 0
    rw [← hgx]
    unfold MultilinearPoly.evalPM
    have hfilt :
        ∑ S : Finset (Fin n), P S * monomialPM K S x =
        ∑ S ∈ lowDegMonomials n d, P S * monomialPM K S x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro S _ hS
      simp [P, hS]
    rw [hfilt, ← Finset.sum_attach (lowDegMonomials n d)]
    apply Finset.sum_congr rfl
    intro S _
    simp [P, S.2]
  have hPzero : P = 0 :=
    evalPM_injective K h2 n (hP0.trans (funext MultilinearPoly.evalPM_zero).symm)
  intro S
  have hS := congr_fun hPzero S.1
  simpa [P, S.2] using hS

/-- **Exact Dimension of `lowDegSubspace01`**: over ANY field `K`,
`finrank K (lowDegSubspace01 K n d) = ∑ k ∈ Finset.range (d + 1), n.choose k`. -/
theorem finrank_lowDegSubspace01_eq (K : Type*) [Field K] (n d : ℕ) :
    Module.finrank K (lowDegSubspace01 K n d) = ∑ k ∈ Finset.range (d + 1), n.choose k := by
  unfold lowDegSubspace01
  rw [finrank_span_eq_card (linearIndependent_monomial01 K n d), Fintype.card_coe,
    card_lowDegMonomials]

/-- **Exact Dimension of `lowDegSubspace`**: over any field `K` with `(2 : K) ≠ 0`,
`finrank K (lowDegSubspace K n d) = ∑ k ∈ Finset.range (d + 1), n.choose k`. -/
theorem finrank_lowDegSubspace_eq (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (n d : ℕ) :
    Module.finrank K (lowDegSubspace K n d) = ∑ k ∈ Finset.range (d + 1), n.choose k := by
  unfold lowDegSubspace
  rw [finrank_span_eq_card (linearIndependent_monomialPM K h2 n d), Fintype.card_coe,
    card_lowDegMonomials]

end LowDegreeSubspace

section ExactDegreeLowerBounds

/-- The `n`-bit Boolean `OR` function valued in `{0, 1} ⊆ K`. -/
def orFunc (K : Type*) [Zero K] [One K] (n : ℕ) (x : Fin n → Bool) : K :=
  if ∃ i : Fin n, x i = true then 1 else 0

/-- The explicit multilinear `{0, 1}`-polynomial representing `OR_n`:
`1 - ∏ i, (1 - x_i) = ∑_{S ≠ ∅} (-(-1)^|S|) ∏_{i ∈ S} x_i`. -/
def orPoly (K : Type*) [CommRing K] (n : ℕ) : MultilinearPoly K n :=
  fun S => if S = ∅ then 0 else -((-1 : K) ^ S.card)

lemma orPoly_eval01 (K : Type*) [CommRing K] (n : ℕ) :
    (orPoly K n).eval01 = orFunc K n := by
  funext x
  have hprod : ∏ i : Fin n, (1 + (-1 : K) * bit01 K (x i)) =
      if ∃ i : Fin n, x i = true then 0 else 1 := by
    split_ifs with h
    · rcases h with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [bit01, hi]
    · push Not at h
      refine Finset.prod_eq_one ?_
      intro i _
      have hfalse : x i = false := Bool.eq_false_iff.mpr (h i)
      simp [bit01, hfalse]
  have hexp := Finset.prod_one_add (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => (-1 : K) * bit01 K (x i))
  have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
    ext S; simp
  rw [hpow] at hexp
  have hor : orFunc K n x = 1 - ∏ i : Fin n, (1 + (-1 : K) * bit01 K (x i)) := by
    rw [hprod]
    unfold orFunc
    split_ifs <;> simp
  rw [hor, hexp]
  have hterm : ∀ S : Finset (Fin n),
      (∏ i ∈ S, (-1 : K) * bit01 K (x i)) = (-1 : K) ^ S.card * monomial01 K S x := by
    intro S
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    rfl
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  have hempty : (-1 : K) ^ (∅ : Finset (Fin n)).card * monomial01 K ∅ x = 1 := by
    simp [monomial01]
  rw [hempty, sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
  unfold MultilinearPoly.eval01 orPoly
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  simp only [↓reduceIte, zero_mul, zero_add]
  apply Finset.sum_congr rfl
  intro S hS
  have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
  simp [hne, neg_mul]

/-- **Exact Degree of `OR_n` over Any Field**: over any field `K` (of arbitrary characteristic),
the unique multilinear `{0, 1}`-polynomial computing `OR_n` has exact degree `n`. -/
theorem orFunc_degree_eq_n (K : Type*) [Field K] (n : ℕ) (P : MultilinearPoly K n)
    (hP : P.eval01 = orFunc K n) : P.degree = n := by
  have hEq : P = orPoly K n := eval01_injective K n (hP.trans (orPoly_eval01 K n).symm)
  subst hEq
  cases n with
  | zero =>
    exact Nat.eq_zero_of_le_zero (MultilinearPoly.degree_le_n _)
  | succ m =>
    apply MultilinearPoly.degree_eq_n_of_univ_ne_zero
    unfold orPoly
    have hne : (Finset.univ : Finset (Fin (m + 1))) ≠ ∅ := Finset.univ_nonempty.ne_empty
    simp only [hne, ↓reduceIte, ne_eq, neg_eq_zero]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

/-- Over any field `K`, no multilinear `{0, 1}`-polynomial of degree `< n` computes `OR_n`. -/
theorem orFunc_not_deg_lt (K : Type*) [Field K] {n d : ℕ} (hd : d < n)
    (P : MultilinearPoly K n) (hP : P.eval01 = orFunc K n) : ¬ P.IsDegLe d := by
  rw [MultilinearPoly.isDegLe_iff_degree_le, orFunc_degree_eq_n K n P hP]
  omega

/-- The `n`-bit parity function valued in `{-1, 1} ⊆ K`:
`parityPM K n x = ∏ i : Fin n, (if x i then -1 else 1)`. -/
def parityPM (K : Type*) [CommRing K] (n : ℕ) (x : Fin n → Bool) : K :=
  ∏ i : Fin n, (if x i then (-1 : K) else 1)

lemma parityPM_eq_monomialPM_univ (K : Type*) [CommRing K] (n : ℕ) :
    parityPM K n = monomialPM K Finset.univ := by
  rfl

/-- The `n`-bit parity function valued in `{0, 1} ⊆ K` (defined over a field of char `≠ 2`
by `(1 - parityPM K n x) / 2`). -/
noncomputable def parity01 (K : Type*) [Field K] (n : ℕ) (x : Fin n → Bool) : K :=
  (2 : K)⁻¹ * (1 - parityPM K n x)

lemma one_sub_two_mul_parity01 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ)
    (x : Fin n → Bool) :
    1 - 2 * parity01 K n x = parityPM K n x := by
  unfold parity01
  rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  ring

/-- **Exact Degree of `PARITY_n` on `{-1, 1}^n`**: over any field `K` with `(2 : K) ≠ 0`,
any multilinear polynomial computing `parityPM K n` on `{-1, 1}^n` has exact degree `n`. -/
theorem parityPM_degree_eq_n (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ)
    (P : MultilinearPoly K n) (hP : P.evalPM = parityPM K n) : P.degree = n := by
  have hsingle :
      MultilinearPoly.evalPM (Pi.single (Finset.univ : Finset (Fin n)) (1 : K)) =
        parityPM K n := by
    funext x
    rw [MultilinearPoly.evalPM_single, one_mul, parityPM_eq_monomialPM_univ]
  have hEq : P = Pi.single Finset.univ 1 := evalPM_injective K h2 n (hP.trans hsingle.symm)
  subst hEq
  apply MultilinearPoly.degree_eq_n_of_univ_ne_zero
  simp

/-- **Exact Degree of `PARITY_n` on `{0, 1}^n`**: over any field `K` with `(2 : K) ≠ 0`,
any multilinear polynomial computing `parityPM K n` on `{0, 1}^n` has exact degree `n`. -/
theorem parityPM_degree01_eq_n (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ)
    (P : MultilinearPoly K n) (hP : P.eval01 = parityPM K n) : P.degree = n := by
  let Q : MultilinearPoly K n := fun T => (-2 : K) ^ T.card
  have hQ : Q.eval01 = parityPM K n := by
    funext x
    rw [parityPM_eq_monomialPM_univ, monomialPM_eq_sum_monomial01]
    have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
      ext S; simp
    rw [hpow]
    rfl
  have hEq : P = Q := eval01_injective K n (hP.trans hQ.symm)
  subst hEq
  apply MultilinearPoly.degree_eq_n_of_univ_ne_zero
  change (-2 : K) ^ (Finset.univ : Finset (Fin n)).card ≠ 0
  exact pow_ne_zero _ (neg_ne_zero.mpr h2)

/-- Combined exact degree theorem for `parityPM` on both `{-1, 1}^n` and `{0, 1}^n`. -/
theorem parity_degree_eq_n (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) :
    (∀ P : MultilinearPoly K n, P.evalPM = parityPM K n → P.degree = n) ∧
    (∀ P : MultilinearPoly K n, P.eval01 = parityPM K n → P.degree = n) :=
  ⟨parityPM_degree_eq_n K h2 n, parityPM_degree01_eq_n K h2 n⟩

/-- Exact degree `n` of `{0, 1}`-valued parity `parity01 K n` on `{0, 1}^n` for `1 ≤ n`. -/
theorem parity01_degree_eq_n (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (P : MultilinearPoly K n) (hP : P.eval01 = parity01 K n) : P.degree = n := by
  let Q : MultilinearPoly K n := fun T =>
    if T = ∅ then 0 else -((2 : K)⁻¹ * (-2 : K) ^ T.card)
  have hQ : Q.eval01 = parity01 K n := by
    funext x
    have hpar : parityPM K n x = ∑ T : Finset (Fin n), (-2 : K) ^ T.card * monomial01 K T x := by
      rw [parityPM_eq_monomialPM_univ, monomialPM_eq_sum_monomial01]
      have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
        ext S; simp
      rw [hpow]
    unfold parity01
    rw [hpar, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    have hempty : (-2 : K) ^ (∅ : Finset (Fin n)).card * monomial01 K ∅ x = 1 := by
      simp [monomial01]
    rw [hempty, sub_add_eq_sub_sub, sub_self, zero_sub, mul_neg, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    unfold MultilinearPoly.eval01 Q
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    simp only [↓reduceIte, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro T hT
    have hne : T ≠ ∅ := (Finset.mem_erase.mp hT).1
    simp [hne]
    ring
  have hEq : P = Q := eval01_injective K n (hP.trans hQ.symm)
  subst hEq
  apply MultilinearPoly.degree_eq_n_of_univ_ne_zero
  have hne : (Finset.univ : Finset (Fin n)) ≠ ∅ := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.univ_nonempty.ne_empty
  simp only [Q, hne, ↓reduceIte, ne_eq, neg_eq_zero, mul_eq_zero, inv_eq_zero, not_or]
  exact ⟨h2, pow_ne_zero _ (neg_ne_zero.mpr h2)⟩

end ExactDegreeLowerBounds

section SmolenskyInapproximability

/-- Complement identity on `{-1, 1}^n`: `χ_T(x) = χ_{Tᶜ}(x) · parityPM(x)`. -/
lemma monomialPM_eq_compl_mul_parityPM {K : Type*} [CommRing K] {n : ℕ}
    (T : Finset (Fin n)) (x : Fin n → Bool) :
    monomialPM K T x = monomialPM K Tᶜ x * parityPM K n x := by
  rw [parityPM_eq_monomialPM_univ, monomialPM_mul]
  congr 1
  ext i
  simp [Finset.mem_symmDiff]

/-- Multiply a multilinear polynomial `P` by the `{-1, 1}`-monomial `χ_U`, reduced modulo
`y_i² = 1`. -/
def MultilinearPoly.mulMonomialPM {K : Type*} [CommRing K] {n : ℕ}
    (U : Finset (Fin n)) (P : MultilinearPoly K n) : MultilinearPoly K n :=
  fun W => P (symmDiff U W)

lemma MultilinearPoly.mulMonomialPM_evalPM {K : Type*} [CommRing K] {n : ℕ}
    (U : Finset (Fin n)) (P : MultilinearPoly K n) (x : Fin n → Bool) :
    (P.mulMonomialPM U).evalPM x = monomialPM K U x * P.evalPM x := by
  unfold MultilinearPoly.evalPM MultilinearPoly.mulMonomialPM
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun W _ => symmDiff U W) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro W₁ _ W₂ _ h
    have := congr_arg (symmDiff U) h
    simpa [symmDiff_symmDiff_cancel_left] using this
  · intro V _
    exact ⟨symmDiff U V, Finset.mem_univ _, symmDiff_symmDiff_cancel_left U V⟩
  · intro W _
    have hW : W = symmDiff U (symmDiff U W) := (symmDiff_symmDiff_cancel_left U W).symm
    conv_lhs => arg 2; rw [hW]
    rw [← monomialPM_mul]
    ring

lemma MultilinearPoly.mulMonomialPM_isDegLe {K : Type*} [CommRing K] {n d : ℕ}
    (U : Finset (Fin n)) {P : MultilinearPoly K n} (hP : P.IsDegLe d) :
    (P.mulMonomialPM U).IsDegLe (U.card + d) := by
  intro W hW
  have h1 : (symmDiff U W).card ≤ d := hP (symmDiff U W) hW
  have hW_eq : W = symmDiff U (symmDiff U W) := (symmDiff_symmDiff_cancel_left U W).symm
  have hsub : symmDiff U (symmDiff U W) ⊆ U ∪ symmDiff U W := by
    intro i hi
    rw [Finset.mem_symmDiff] at hi
    rw [Finset.mem_union]
    rcases hi with ⟨hU, _⟩ | ⟨hV, _⟩
    · exact Or.inl hU
    · exact Or.inr hV
  calc
    W.card = (symmDiff U (symmDiff U W)).card := by rw [← hW_eq]
    _ ≤ (U ∪ symmDiff U W).card := Finset.card_le_card hsub
    _ ≤ U.card + (symmDiff U W).card := Finset.card_union_le U (symmDiff U W)
    _ ≤ U.card + d := Nat.add_le_add_left h1 U.card

/-- Linear restriction map from `lowDegSubspace K n d` to functions on a subset
`S : Finset (Fin n → Bool)`. -/
def restrictTo (K : Type*) [Field K] {n : ℕ} (S : Finset (Fin n → Bool)) (d : ℕ) :
    lowDegSubspace K n d →ₗ[K] (S → K) where
  toFun f x := f.1 x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Smolensky's Degree-Reduction Lemma (1987)**:
Let `K` be a field with `(2 : K) ≠ 0`, let `P : MultilinearPoly K n` have degree `≤ d`, and
let `S : Finset (Fin n → Bool)` be a set on which `P.evalPM` agrees with `parityPM K n`.
Then every function `g : S → K` is the restriction to `S` of a multilinear polynomial of
degree at most `n / 2 + d` — equivalently, `restrictTo K S (n / 2 + d)` is surjective. -/
theorem smolensky_degree_reduction {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n d : ℕ}
    (P : MultilinearPoly K n) (hP : P.IsDegLe d)
    (S : Finset (Fin n → Bool)) (hS : ∀ x ∈ S, P.evalPM x = parityPM K n x) :
    Function.Surjective (restrictTo K S (n / 2 + d)) := by
  intro g
  let gExt : (Fin n → Bool) → K := fun x => if hx : x ∈ S then g ⟨x, hx⟩ else 0
  let R : MultilinearPoly K n := fourierCoeff gExt
  have hR : R.evalPM = gExt := evalPM_fourierCoeff h2 gExt
  let redMon (T : Finset (Fin n)) : MultilinearPoly K n :=
    if T.card ≤ n / 2 then Pi.single T 1 else P.mulMonomialPM Tᶜ
  have hredDeg : ∀ T : Finset (Fin n), (redMon T).IsDegLe (n / 2 + d) := by
    intro T
    dsimp only [redMon]
    split_ifs with hT
    · exact MultilinearPoly.isDegLe_single T 1 (hT.trans (Nat.le_add_right _ _))
    · have hcompl : Tᶜ.card ≤ n / 2 := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      exact (MultilinearPoly.mulMonomialPM_isDegLe Tᶜ hP).mono (Nat.add_le_add_right hcompl d)
  have hredAgree : ∀ T : Finset (Fin n), ∀ x ∈ S, (redMon T).evalPM x = monomialPM K T x := by
    intro T x hx
    dsimp only [redMon]
    split_ifs with hT
    · rw [MultilinearPoly.evalPM_single, one_mul]
    · rw [MultilinearPoly.mulMonomialPM_evalPM, hS x hx, ← monomialPM_eq_compl_mul_parityPM]
  let Q : MultilinearPoly K n := ∑ T : Finset (Fin n), R T • redMon T
  have hQdeg : Q.IsDegLe (n / 2 + d) :=
    MultilinearPoly.IsDegLe.sum Finset.univ _ (fun T _ => (hredDeg T).smul (R T))
  have hQmem : Q.evalPM ∈ lowDegSubspace K n (n / 2 + d) :=
    (mem_lowDegSubspace_iff Q.evalPM).mpr ⟨Q, hQdeg, rfl⟩
  refine ⟨⟨Q.evalPM, hQmem⟩, ?_⟩
  funext ⟨x, hx⟩
  change Q.evalPM x = g ⟨x, hx⟩
  dsimp only [Q]
  rw [MultilinearPoly.evalPM_sum]
  have hterm : ∀ T : Finset (Fin n),
      (R T • redMon T).evalPM x = R T * monomialPM K T x := by
    intro T
    rw [MultilinearPoly.evalPM_smul, hredAgree T x hx]
  simp_rw [hterm]
  change R.evalPM x = g ⟨x, hx⟩
  rw [hR]
  simp [gExt, hx]

/-- Explicit polynomial form of Smolensky's degree-reduction lemma: every `g : S → K` is
realized on `S` by a multilinear polynomial `Q` of degree at most `n / 2 + d`. -/
theorem smolensky_degree_reduction_poly {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n d : ℕ}
    (P : MultilinearPoly K n) (hP : P.IsDegLe d)
    (S : Finset (Fin n → Bool)) (hS : ∀ x ∈ S, P.evalPM x = parityPM K n x)
    (g : S → K) :
    ∃ Q : MultilinearPoly K n, Q.IsDegLe (n / 2 + d) ∧ ∀ x : S, Q.evalPM x.1 = g x := by
  obtain ⟨⟨f, hf⟩, hfg⟩ := smolensky_degree_reduction h2 P hP S hS g
  obtain ⟨Q, hQdeg, rfl⟩ := (mem_lowDegSubspace_iff f).mp hf
  exact ⟨Q, hQdeg, fun x => congr_fun hfg x⟩

/-- **Smolensky's (1987) Parity Inapproximability Theorem (`{-1, 1}` inputs)**:
Over any field `K` with `(2 : K) ≠ 0`, any multilinear polynomial `P` of degree at most `d`
agrees with `parityPM K n` on at most `∑ k ∈ Finset.range (n / 2 + d + 1), n.choose k` inputs. -/
theorem smolensky_parity_inapprox {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n d : ℕ}
    (P : MultilinearPoly K n) (hP : P.IsDegLe d)
    (S : Finset (Fin n → Bool)) (hS : ∀ x ∈ S, P.evalPM x = parityPM K n x) :
    S.card ≤ ∑ k ∈ Finset.range (n / 2 + d + 1), n.choose k := by
  have hsurj := smolensky_degree_reduction h2 P hP S hS
  have hfin : Module.finrank K (S → K) ≤ Module.finrank K (lowDegSubspace K n (n / 2 + d)) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  have hdom : Module.finrank K (S → K) = S.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  rw [hdom] at hfin
  exact hfin.trans (finrank_lowDegSubspace_le K n (n / 2 + d))

/-- **Smolensky's (1987) Parity Inapproximability Theorem (`{0, 1}` inputs, `{-1, 1}` parity)**:
Over any field `K` with `(2 : K) ≠ 0`, any multilinear polynomial `P` of degree at most `d`
evaluated on `{0, 1}^n` agrees with `parityPM K n` on at most
`∑ k ∈ Finset.range (n / 2 + d + 1), n.choose k` inputs. -/
theorem smolensky_parity_inapprox_01 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n d : ℕ}
    (P : MultilinearPoly K n) (hP : P.IsDegLe d)
    (S : Finset (Fin n → Bool)) (hS : ∀ x ∈ S, P.eval01 x = parityPM K n x) :
    S.card ≤ ∑ k ∈ Finset.range (n / 2 + d + 1), n.choose k := by
  apply smolensky_parity_inapprox h2 P.toPolyPM (MultilinearPoly.toPolyPM_isDegLe hP) S
  intro x hx
  rw [MultilinearPoly.toPolyPM_evalPM h2 P x, hS x hx]

/-- **Smolensky's Parity Inapproximability Theorem (`{0, 1}` inputs and `{0, 1}` parity)**:
Over any field `K` with `(2 : K) ≠ 0`, any multilinear polynomial `P` of degree at most `d`
evaluated on `{0, 1}^n` agrees with `parity01 K n` on at most
`∑ k ∈ Finset.range (n / 2 + d + 1), n.choose k` inputs. -/
theorem smolensky_parity01_inapprox_01 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n d : ℕ}
    (P : MultilinearPoly K n) (hP : P.IsDegLe d)
    (S : Finset (Fin n → Bool)) (hS : ∀ x ∈ S, P.eval01 x = parity01 K n x) :
    S.card ≤ ∑ k ∈ Finset.range (n / 2 + d + 1), n.choose k := by
  let Q : MultilinearPoly K n := Pi.single (∅ : Finset (Fin n)) (1 : K) - (2 : K) • P
  have hQdeg : Q.IsDegLe d :=
    (MultilinearPoly.isDegLe_single ∅ 1 (Nat.zero_le d)).sub (hP.smul 2)
  apply smolensky_parity_inapprox_01 h2 Q hQdeg S
  intro x hx
  have hQx : Q.eval01 x = 1 - 2 * P.eval01 x := by
    have h1 : MultilinearPoly.eval01 (Pi.single (∅ : Finset (Fin n)) (1 : K)) x = 1 := by
      rw [MultilinearPoly.eval01_single, one_mul]
      simp [monomial01]
    have h2' : (-((2 : K) • P)).eval01 x = -(2 * P.eval01 x) := by
      have : -((2 : K) • P) = (-2 : K) • P := by
        funext T
        simp [neg_mul]
      rw [this, MultilinearPoly.eval01_smul]
      ring
    dsimp only [Q]
    rw [sub_eq_add_neg, MultilinearPoly.eval01_add, h1, h2', sub_eq_add_neg]
  rw [hQx, hS x hx, one_sub_two_mul_parity01 h2]

lemma zmod_two_ne_zero_of_odd_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ p := hp.out.two_le
  exact hp2 (le_antisymm hle hge)

/-- **Smolensky's (1987) Parity Inapproximability over `ZMod p` for Odd Prime `p`**:
For every prime `p ≠ 2`, any degree-`≤ d` multilinear polynomial over `𝔽_p = ZMod p` agrees
with `PARITY_n` on at most `∑ k ∈ Finset.range (n / 2 + d + 1), n.choose k` inputs. -/
theorem smolensky_parity_inapprox_zmod_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n d : ℕ}
    (P : MultilinearPoly (ZMod p) n) (hP : P.IsDegLe d)
    (S : Finset (Fin n → Bool)) (hS : ∀ x ∈ S, P.evalPM x = parityPM (ZMod p) n x) :
    S.card ≤ ∑ k ∈ Finset.range (n / 2 + d + 1), n.choose k :=
  smolensky_parity_inapprox (zmod_two_ne_zero_of_odd_prime hp2) P hP S hS

/-- `{0, 1}`-input specialization of Smolensky's inapproximability theorem over `ZMod p` for
any odd prime `p`. -/
theorem smolensky_parity_inapprox_01_zmod_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n d : ℕ}
    (P : MultilinearPoly (ZMod p) n) (hP : P.IsDegLe d)
    (S : Finset (Fin n → Bool)) (hS : ∀ x ∈ S, P.eval01 x = parityPM (ZMod p) n x) :
    S.card ≤ ∑ k ∈ Finset.range (n / 2 + d + 1), n.choose k :=
  smolensky_parity_inapprox_01 (zmod_two_ne_zero_of_odd_prime hp2) P hP S hS

/-- **Smolensky's Quantitative Error Lower Bound**:
Over any field `K` with `(2 : K) ≠ 0`, any degree-`≤ d` polynomial disagrees with `parityPM K n`
on at least `∑ k ∈ Finset.Ioc (n / 2 + d) n, n.choose k` inputs. -/
theorem smolensky_error_lower_bound {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n d : ℕ}
    (P : MultilinearPoly K n) (hP : P.IsDegLe d)
    (S : Finset (Fin n → Bool)) (hS : ∀ x ∈ S, P.evalPM x = parityPM K n x) :
    ∑ k ∈ Finset.Ioc (n / 2 + d) n, n.choose k ≤ (Finset.univ \ S).card := by
  by_cases hle : n / 2 + d ≤ n
  · have hagree : S.card ≤ ∑ k ∈ Finset.range (n / 2 + d + 1), n.choose k :=
      smolensky_parity_inapprox h2 P hP S hS
    have htot : S.card + (Finset.univ \ S).card = 2 ^ n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hcard : S.card ≤ 2 ^ n := by
        calc
          S.card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ S
          _ = 2 ^ n := by simp
      omega
    have hsplit :
        (∑ k ∈ Finset.range (n / 2 + d + 1), n.choose k) +
          (∑ k ∈ Finset.Ioc (n / 2 + d) n, n.choose k) = 2 ^ n := by
      have hunion :
          Finset.range (n / 2 + d + 1) ∪ Finset.Ioc (n / 2 + d) n = Finset.range (n + 1) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
        omega
      have hdisj : Disjoint (Finset.range (n / 2 + d + 1)) (Finset.Ioc (n / 2 + d) n) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ioc] at hk1 hk2
        omega
      rw [← Finset.sum_union hdisj, hunion, Nat.sum_range_choose]
    omega
  · have hemp : Finset.Ioc (n / 2 + d) n = ∅ := by
      ext k
      simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty]
    exact Nat.zero_le _

/-- Qualitative consequence: whenever `n / 2 + d < n` (in particular for `d = 0` and `n ≥ 1`),
no degree-`≤ d` polynomial can agree with `parityPM K n` on all of `{0, 1}^n`. -/
theorem smolensky_not_all_inputs {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n d : ℕ}
    (hd : n / 2 + d < n)
    (P : MultilinearPoly K n) (hP : P.IsDegLe d)
    (S : Finset (Fin n → Bool)) (hS : ∀ x ∈ S, P.evalPM x = parityPM K n x) :
    S ≠ Finset.univ := by
  intro hU
  have herr := smolensky_error_lower_bound h2 P hP S hS
  rw [hU, Finset.sdiff_self, Finset.card_empty] at herr
  have hmem : n ∈ Finset.Ioc (n / 2 + d) n := Finset.mem_Ioc.mpr ⟨hd, le_rfl⟩
  have hpos : 1 ≤ ∑ k ∈ Finset.Ioc (n / 2 + d) n, n.choose k := by
    calc
      1 = n.choose n := (Nat.choose_self n).symm
      _ ≤ ∑ k ∈ Finset.Ioc (n / 2 + d) n, n.choose k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  omega

end SmolenskyInapproximability

end ComplexityTheory
