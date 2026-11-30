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
public import FormalConjectures.ErdosProblems.«228»
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Zify
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Positivity

/-!
# Ben Green's Open Problem 84

Erdős's two-sided version of this question, $\sqrt{N} \ll |P(z)| \ll \sqrt{N}$ on the unit
circle, is `Erdos228.erdos_228` in `FormalConjectures.ErdosProblems.«228»`.

*References:*
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.84)
- [BBMST20] Balister, P., Bollobás, B., Morris, R., Sahasrabudhe, J. and Tiba, M., *Flat
  Littlewood polynomials exist*. Ann. of Math. (2) 192 (2020), 977--1004.
  [arXiv:1907.09464](https://arxiv.org/abs/1907.09464)
- [JKS13] Jedwab, J., Katz, D. J. and Schmidt, K.-U., *Advances in the merit factor problem for
  binary sequences*. J. Combin. Theory Ser. A 120 (2013), 882--906.
  [arXiv:1205.0626](https://arxiv.org/abs/1205.0626)
- [OAI26a] OpenAI, *Asymptotically minimal maxima of real Littlewood polynomials*. OpenAI Math
  Release preprint (2026).
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026/paper.pdf
-/

@[expose] public section

section
open Polynomial Finset BigOperators
open scoped Classical

-- ===== /tmp/v3s4_84_s1.lean =====
namespace Green84Proof

section Stepanov

variable {E : Type*} [Field E]

/-- Helper: `(X^Q + C c)^i` has zero `a`-th coefficient for `0 < a < Q`. -/
lemma coeff_X_pow_add_C_pow_eq_zero {Q i a : ℕ} (c : E) (ha0 : 0 < a) (haQ : a < Q) :
    ((X ^ Q + C c) ^ i).coeff a = 0 := by
  rw [add_pow, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k _
  have hrw : (X ^ Q) ^ k * C c ^ (i - k) * (i.choose k : Polynomial E) =
      C (c ^ (i - k) * (i.choose k : E)) * X ^ (k * Q) := by
    rw [← pow_mul, mul_comm Q k, map_mul, map_pow, map_natCast]
    ring
  rw [hrw, coeff_C_mul_X_pow]
  rw [if_neg]
  intro h
  cases k with
  | zero => simp at h; omega
  | succ k' =>
    have : Q ≤ (k' + 1) * Q := Nat.le_mul_of_pos_left Q (Nat.succ_pos k')
    omega

/-- Evaluation of `hasseDeriv r (u * (X - C g)^(i * Q))` at `x ∈ E` when `Q = p^e` and `x^Q = x`, `g^Q = g`. -/
lemma eval_hasseDeriv_mul_X_sub_C_pow_Q
    {p e : ℕ} [Fact p.Prime] [CharP E p]
    (u : Polynomial E) (g x : E) (i r : ℕ)
    (hxQ : x ^ (p ^ e) = x) (hgQ : g ^ (p ^ e) = g) (hr : r < p ^ e) :
    eval x (hasseDeriv r (u * (X - C g) ^ (i * p ^ e))) =
      (x - g) ^ i * eval x (hasseDeriv r u) := by
  rw [hasseDeriv_mul, eval_finsetSum]
  have hterm : ∀ ab ∈ HasAntidiagonal.antidiagonal r,
      eval x (hasseDeriv ab.1 u * hasseDeriv ab.2 ((X - C g) ^ (i * p ^ e))) =
        if ab.2 = 0 then (x - g) ^ i * eval x (hasseDeriv r u) else 0 := by
    intro ⟨a, b⟩ hab
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    rw [eval_mul]
    by_cases hb : b = 0
    · subst hb
      simp only [add_zero] at hab
      subst hab
      simp only [↓reduceIte, hasseDeriv_zero, LinearMap.id_apply, eval_pow, eval_sub, eval_X,
        eval_C]
      rw [pow_mul', sub_pow_char_pow, hxQ, hgQ, mul_comm]
    · simp only [hb, ↓reduceIte]
      have hbd : eval x (hasseDeriv b ((X - C g) ^ (i * p ^ e))) = 0 := by
        rw [← taylor_coeff]
        have ht : taylor x ((X - C g) ^ (i * p ^ e)) =
            (X ^ (p ^ e) + C ((x - g) ^ (p ^ e))) ^ i := by
          rw [taylor_apply, pow_mul', Polynomial.pow_comp]
          congr 1
          rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
            add_sub_assoc, ← C_sub, add_pow_char_pow, ← C_pow]
        rw [ht]
        exact coeff_X_pow_add_C_pow_eq_zero _ (Nat.pos_of_ne_zero hb) (by omega)
      rw [hbd, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilt : (HasAntidiagonal.antidiagonal r).filter (fun ab => ab.2 = 0) = {(r, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [hfilt, Finset.sum_singleton]

/-- Taylor shift tail of `f` as a polynomial in `Y` over `E[X]`: `f(X + Y) = C f + Y * G`. -/
noncomputable def taylorShiftTail (f : Polynomial E) : Polynomial (Polynomial E) :=
  ∑ t ∈ Finset.Icc 1 f.natDegree, C (hasseDeriv t f) * X ^ (t - 1)

lemma taylorShiftTail_coeff_coeff_eq_zero (f : Polynomial E) {M : ℕ} (hf : f.natDegree ≤ M)
    (k u d : ℕ) (h : k * M < d + u + k) :
    (((taylorShiftTail f) ^ k).coeff u).coeff d = 0 := by
  induction k generalizing u d with
  | zero =>
    simp only [pow_zero, zero_mul, add_zero] at h ⊢
    by_cases hu : u = 0
    · subst hu
      simp only [coeff_one, ↓reduceIte]
      rw [if_neg (by omega)]
    · rw [coeff_one, if_neg hu, coeff_zero]
  | succ k ih =>
    rw [pow_succ, coeff_mul, finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro ⟨u1, u2⟩ hu
    rw [HasAntidiagonal.mem_antidiagonal] at hu
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ⟨d1, d2⟩ hd
    rw [HasAntidiagonal.mem_antidiagonal] at hd
    by_cases h1 : k * M < d1 + u1 + k
    · rw [ih u1 d1 h1, zero_mul]
    · have h2 : M < d2 + u2 + 1 := by
        have hkm : (k + 1) * M = k * M + M := by ring
        omega
      have hG : ((taylorShiftTail f).coeff u2).coeff d2 = 0 := by
        unfold taylorShiftTail
        rw [finsetSum_coeff, finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro t ht
        rw [Finset.mem_Icc] at ht
        rw [coeff_C_mul_X_pow]
        split_ifs with htu
        · rw [hasseDeriv_coeff]
          have hdeg : f.natDegree < d2 + t := by omega
          rw [coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
        · rw [coeff_zero]
      rw [hG, mul_zero]

/-- Key Hasse-derivative identity: `f^s * hasseDeriv s (f^m) = f^m * P` with `deg P ≤ s * (M - 1)`. -/
lemma exists_poly_hasseDeriv_pow (f : Polynomial E) {M : ℕ} (hf : f.natDegree ≤ M)
    (m s : ℕ) (hsm : s ≤ m) :
    ∃ P : Polynomial E,
      (∀ d, s * (M - 1) < d → P.coeff d = 0) ∧
      f ^ s * hasseDeriv s (f ^ m) = f ^ m * P := by
  set G := taylorShiftTail f
  refine ⟨∑ k ∈ Finset.range (s + 1), (m.choose k : Polynomial E) * f ^ (s - k) * (G ^ k).coeff (s - k), ?_, ?_⟩
  · intro d hd
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [mul_assoc, ← C_eq_natCast, coeff_C_mul, coeff_mul]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro ⟨d1, d2⟩ hd12
    rw [HasAntidiagonal.mem_antidiagonal] at hd12
    by_cases h1 : (s - k) * M < d1
    · have hfpow : (f ^ (s - k)).natDegree < d1 :=
        lt_of_le_of_lt (le_trans natDegree_pow_le (Nat.mul_le_mul_left _ hf)) h1
      rw [coeff_eq_zero_of_natDegree_lt hfpow, zero_mul]
    · have h2 : k * M < d2 + (s - k) + k := by
        have hM : s * M ≤ s * (M - 1) + s := by
          cases M with
          | zero => simp
          | succ M' => simp only [Nat.add_sub_cancel]; ring_nf; omega
        have hsplit : (s - k) * M + k * M = s * M := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      rw [taylorShiftTail_coeff_coeff_eq_zero f hf k (s - k) d2 h2, mul_zero]
  · have hshift_eval : ∀ g : Polynomial E, ∀ n : ℕ,
        (g.eval₂RingHom (C.comp C) (C X + X)).coeff n = hasseDeriv n g := by
      intro g n
      induction g using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [map_add, coeff_add, hp, hq]
      | monomial k a =>
        simp only [coe_eval₂RingHom, eval₂_monomial, RingHom.comp_apply, add_comm (C X) X,
          add_pow, finsetSum_coeff, Finset.mul_sum]
        by_cases hnk : n ≤ k
        · rw [Finset.sum_eq_single n]
          · have hrw : C (C a) * (X ^ n * C X ^ (k - n) * (k.choose n : Polynomial (Polynomial E))) =
                C (C (↑(k.choose n) * a) * X ^ (k - n)) * X ^ n := by
              simp only [map_mul, map_pow, map_natCast]; ring
            rw [hrw, coeff_C_mul_X_pow, if_pos rfl, hasseDeriv_monomial,
              ← C_mul_X_pow_eq_monomial]
          · intro b _ hbn
            have hrw : C (C a) * (X ^ b * C X ^ (k - b) * (k.choose b : Polynomial (Polynomial E))) =
                C (C (↑(k.choose b) * a) * X ^ (k - b)) * X ^ b := by
              simp only [map_mul, map_pow, map_natCast]; ring
            rw [hrw, coeff_C_mul_X_pow, if_neg (Ne.symm hbn)]
          · intro hn
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk)) hn
        · push Not at hnk
          rw [hasseDeriv_monomial, Nat.choose_eq_zero_of_lt hnk]
          simp only [Nat.cast_zero, zero_mul, map_zero]
          apply Finset.sum_eq_zero
          intro b hb
          rw [Finset.mem_range] at hb
          have hrw : C (C a) * (X ^ b * C X ^ (k - b) * (k.choose b : Polynomial (Polynomial E))) =
              C (C (↑(k.choose b) * a) * X ^ (k - b)) * X ^ b := by
            simp only [map_mul, map_pow, map_natCast]; ring
          rw [hrw, coeff_C_mul_X_pow, if_neg (by omega)]
    have hshift_f : f.eval₂RingHom (C.comp C) (C X + X) = C f + X * G := by
      apply Polynomial.ext
      intro n
      rw [hshift_eval f n]
      cases n with
      | zero =>
        simp only [hasseDeriv_zero, LinearMap.id_apply, coeff_add, coeff_C_zero, coeff_X_mul_zero,
          add_zero]
      | succ n' =>
        simp only [coeff_add, coeff_C_succ, zero_add, coeff_X_mul]
        unfold G taylorShiftTail
        rw [finsetSum_coeff]
        by_cases hdeg : n' + 1 ≤ f.natDegree
        · rw [Finset.sum_eq_single (n' + 1)]
          · simp
          · intro t ht htn
            rw [Finset.mem_Icc] at ht
            rw [coeff_C_mul_X_pow, if_neg (by omega)]
          · intro hmem
            rw [Finset.mem_Icc] at hmem
            omega
        · push Not at hdeg
          rw [hasseDeriv_eq_zero_of_lt_natDegree f (n' + 1) hdeg]
          symm
          apply Finset.sum_eq_zero
          intro t ht
          rw [Finset.mem_Icc] at ht
          rw [coeff_C_mul_X_pow, if_neg (by omega)]
    have hpow : hasseDeriv s (f ^ m) =
        ∑ k ∈ Finset.range (s + 1), (m.choose k : Polynomial E) * f ^ (m - k) * (G ^ k).coeff (s - k) := by
      have h1 : hasseDeriv s (f ^ m) = ((f ^ m).eval₂RingHom (C.comp C) (C X + X)).coeff s :=
        (hshift_eval (f ^ m) s).symm
      rw [h1, map_pow, hshift_f, add_comm (C f) (X * G), add_pow, finsetSum_coeff]
      have hsub : Finset.range (s + 1) ⊆ Finset.range (m + 1) :=
        Finset.range_mono (Nat.succ_le_succ hsm)
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        have hrw : (X * G) ^ k * C f ^ (m - k) * (m.choose k : Polynomial (Polynomial E)) =
            C ((m.choose k : Polynomial E) * f ^ (m - k)) * (X ^ k * G ^ k) := by
          rw [mul_pow, map_mul, map_pow, map_natCast]
          ring
        rw [hrw, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), mul_assoc]
      · intro k hk hks
        rw [Finset.mem_range] at hk hks
        push Not at hks
        have hrw : (X * G) ^ k * C f ^ (m - k) * (m.choose k : Polynomial (Polynomial E)) =
            X ^ k * (G ^ k * C f ^ (m - k) * (m.choose k : Polynomial (Polynomial E))) := by
          rw [mul_pow]; ring
        rw [hrw, coeff_X_pow_mul', if_neg (by omega)]
    rw [hpow, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hexp : s + (m - k) = m + (s - k) := by omega
    calc f ^ s * ((m.choose k : Polynomial E) * f ^ (m - k) * (G ^ k).coeff (s - k))
        = (m.choose k : Polynomial E) * (f ^ s * f ^ (m - k)) * (G ^ k).coeff (s - k) := by ring
      _ = (m.choose k : Polynomial E) * f ^ (s + (m - k)) * (G ^ k).coeff (s - k) := by rw [pow_add]
      _ = (m.choose k : Polynomial E) * f ^ (m + (s - k)) * (G ^ k).coeff (s - k) := by rw [hexp]
      _ = f ^ m * ((m.choose k : Polynomial E) * f ^ (s - k) * (G ^ k).coeff (s - k)) := by
            rw [pow_add]; ring

lemma rootMultiplicity_pow_eq (g : E) (f : Polynomial E) (hf : f ≠ 0) (k : ℕ) :
    rootMultiplicity g (f ^ k) = k * rootMultiplicity g f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hf) hf), ih]
    ring

/-- Non-vanishing of the Stepanov auxiliary polynomial via `ord_g`-disjointness. -/
lemma stepanov_phi_ne_zero
    {I D L Q N : ℕ} (hLN : L ≤ N) (hDN : D * N + 1 = Q)
    (f : Polynomial E) (g : E) (hf_ne : f ≠ 0) (hg_mult : rootMultiplicity g f = 1)
    (b : Fin I × Fin D → Polynomial E)
    (hb_deg : ∀ ij, ∀ d, L ≤ d → (b ij).coeff d = 0)
    (hb_ne : ∃ ij, b ij ≠ 0) :
    ∑ ij : Fin I × Fin D, b ij * (X - C g) ^ (ij.1.1 * Q) * f ^ (ij.2.1 * N) ≠ 0 := by
  let term : Fin I × Fin D → Polynomial E :=
    fun ij => b ij * (X - C g) ^ (ij.1.1 * Q) * f ^ (ij.2.1 * N)
  have hterm_ne : ∀ ij, b ij ≠ 0 → term ij ≠ 0 := by
    intro ij hbij
    exact mul_ne_zero (mul_ne_zero hbij (pow_ne_zero _ (X_sub_C_ne_zero g))) (pow_ne_zero _ hf_ne)
  have hrm : ∀ ij, b ij ≠ 0 →
      rootMultiplicity g (term ij) = rootMultiplicity g (b ij) + ij.1.1 * Q + ij.2.1 * N := by
    intro ij hbij
    dsimp only [term]
    rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hbij (pow_ne_zero _ (X_sub_C_ne_zero g)))
      (pow_ne_zero _ hf_ne))]
    rw [rootMultiplicity_mul (mul_ne_zero hbij (pow_ne_zero _ (X_sub_C_ne_zero g)))]
    rw [rootMultiplicity_X_sub_C_pow, rootMultiplicity_pow_eq g f hf_ne, hg_mult, mul_one]
  have hrm_lt : ∀ ij, b ij ≠ 0 → rootMultiplicity g (b ij) < L := by
    intro ij hbij
    have h1 : rootMultiplicity g (b ij) ≤ (b ij).natDegree := by
      rw [← count_roots]
      exact le_trans (Multiset.count_le_card g _) (card_roots' _)
    have h2 : (b ij).natDegree < L := by
      by_contra hge
      push Not at hge
      exact leadingCoeff_ne_zero.mpr hbij (hb_deg ij _ hge)
    omega
  have hrm_inj : ∀ ij ij', b ij ≠ 0 → b ij' ≠ 0 → ij ≠ ij' →
      rootMultiplicity g (term ij) ≠ rootMultiplicity g (term ij') := by
    intro ⟨i, j⟩ ⟨i', j'⟩ h1 h2 hne
    rw [hrm ⟨i, j⟩ h1, hrm ⟨i', j'⟩ h2]
    simp only
    have hl1 := hrm_lt ⟨i, j⟩ h1
    have hl2 := hrm_lt ⟨i', j'⟩ h2
    have hj : j.1 < D := j.2
    have hj' : j'.1 < D := j'.2
    by_cases hi : i.1 < i'.1
    · have hstep : rootMultiplicity g (b (i, j)) + i.1 * Q + j.1 * N < (i.1 + 1) * Q := by
        have : (j.1 + 1) * N ≤ D * N := Nat.mul_le_mul_right N hj
        nlinarith
      have hstep2 : (i.1 + 1) * Q ≤ i'.1 * Q := Nat.mul_le_mul_right Q hi
      omega
    · by_cases hi' : i'.1 < i.1
      · have hstep : rootMultiplicity g (b (i', j')) + i'.1 * Q + j'.1 * N < (i'.1 + 1) * Q := by
          have : (j'.1 + 1) * N ≤ D * N := Nat.mul_le_mul_right N hj'
          nlinarith
        have hstep2 : (i'.1 + 1) * Q ≤ i.1 * Q := Nat.mul_le_mul_right Q hi'
        omega
      · have hieq : i = i' := Fin.ext (by omega)
        subst hieq
        have hjne : j.1 ≠ j'.1 := fun h => hne (by ext <;> simp [h])
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · have : (j.1 + 1) * N ≤ j'.1 * N := Nat.mul_le_mul_right N hlt
          nlinarith
        · have : (j'.1 + 1) * N ≤ j.1 * N := Nat.mul_le_mul_right N hgt
          nlinarith
  intro hsum_zero
  let S := Finset.univ.filter (fun ij : Fin I × Fin D => b ij ≠ 0)
  have hSne : S.Nonempty := by
    rcases hb_ne with ⟨ij, hij⟩
    exact ⟨ij, Finset.mem_filter.mpr ⟨Finset.mem_univ ij, hij⟩⟩
  obtain ⟨ij₀, hij₀S, hmin⟩ := Finset.exists_min_image S (fun ij => rootMultiplicity g (term ij)) hSne
  have hbij₀ : b ij₀ ≠ 0 := (Finset.mem_filter.mp hij₀S).2
  set v₀ := rootMultiplicity g (term ij₀)
  have hsumS : ∑ ij ∈ S, term ij = 0 := by
    rw [← hsum_zero]
    apply Finset.sum_subset (Finset.subset_univ S)
    intro ij _ hij
    have hbij : b ij = 0 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hij
      exact hij
    simp [term, hbij]
  have hsplit : term ij₀ = - ∑ ij ∈ S.erase ij₀, term ij := by
    have := Finset.add_sum_erase S term hij₀S
    rw [hsumS] at this
    exact eq_neg_of_add_eq_zero_left this
  have hdvd : (X - C g) ^ (v₀ + 1) ∣ term ij₀ := by
    rw [hsplit]
    apply dvd_neg.mpr
    apply Finset.dvd_sum
    intro ij hij
    have hijS : ij ∈ S := Finset.mem_of_mem_erase hij
    have hijne : ij ≠ ij₀ := Finset.ne_of_mem_erase hij
    have hbij : b ij ≠ 0 := (Finset.mem_filter.mp hijS).2
    have hle := hmin ij hijS
    have hne' := hrm_inj ij₀ ij hbij₀ hbij (Ne.symm hijne)
    have hlt : v₀ + 1 ≤ rootMultiplicity g (term ij) := by omega
    exact (le_rootMultiplicity_iff (hterm_ne ij hbij)).mp hlt
  have hcontra : v₀ + 1 ≤ v₀ := (le_rootMultiplicity_iff (hterm_ne ij₀ hbij₀)).mpr hdvd
  omega

lemma natDegree_le_of_coeff_zero {p : Polynomial E} {n : ℕ}
    (h : ∀ d, n < d → p.coeff d = 0) : p.natDegree ≤ n := by
  by_contra hgt
  push Not at hgt
  have hp0 : p ≠ 0 := by intro hp; simp [hp] at hgt
  exact leadingCoeff_ne_zero.mpr hp0 (h p.natDegree hgt)

/-- Main Stepanov upper bound on `#{x ∈ E | f(x)^((Q-1)/D) = γ}` for `Q = K_sq^2 = p^e`. -/
lemma stepanov_count_le
    [Fintype E] {p e K_sq D M : ℕ} [Fact p.Prime] [CharP E p]
    (hQ : Fintype.card E = K_sq ^ 2) (hpow : K_sq ^ 2 = p ^ e)
    (hD_pos : 0 < D) (hD_dvd : D ∣ K_sq ^ 2 - 1)
    (hK_ge : max (D + 1) 4 ≤ K_sq)
    (f : Polynomial E) (hf_deg : f.natDegree ≤ M) (hM_pos : 1 ≤ M)
    (g : E) (hg_mult : rootMultiplicity g f = 1)
    (γ : E) (hγ : γ ≠ 0) :
    ((Finset.univ.filter (fun x : E => f.eval x ^ ((K_sq ^ 2 - 1) / D) = γ)).card : ℝ) ≤
      (K_sq ^ 2 : ℝ) / (D : ℝ) + (2 * M + 2 : ℝ) * (K_sq : ℝ) := by
  set Q := K_sq ^ 2
  set K := K_sq
  set N := (Q - 1) / D
  set L := N
  set I := K / D + M + 2
  have hK_ge4 : 4 ≤ K := le_trans (le_max_right _ _) hK_ge
  have hK_geD : D + 1 ≤ K := le_trans (le_max_left _ _) hK_ge
  have hQ_pos : 1 ≤ Q := by dsimp only [Q]; nlinarith only [hK_ge4]
  have hDN : D * N = Q - 1 := Nat.mul_div_cancel' hD_dvd
  have hDN1 : D * N + 1 = Q := by omega
  have hKN : K ≤ N := by
    have hQeq : Q = K ^ 2 := rfl
    have : D * K ≤ D * N := by nlinarith only [hK_geD, hK_ge4, hDN1, hQeq]
    exact Nat.le_of_mul_le_mul_left this hD_pos
  have hKQ : K < Q := by dsimp only [Q]; nlinarith only [hK_ge4]
  have hN_pos : 1 ≤ N := by omega
  have hf_ne : f ≠ 0 := by
    intro hf0
    simp [hf0] at hg_mult
  -- Construct `P_{j, s}` for all `j : Fin D, s : Fin K` with `f^s * hasseDeriv s (f^(j*N)) = f^(j*N) * P_{j,s}`.
  have hexP : ∀ (j : Fin D) (s : Fin K), ∃ P : Polynomial E,
      (∀ d, s.1 * (M - 1) < d → P.coeff d = 0) ∧
      f ^ s.1 * hasseDeriv s.1 (f ^ (j.1 * N)) = f ^ (j.1 * N) * P := by
    intro j s
    by_cases hj : j.1 = 0
    · by_cases hs : s.1 = 0
      · refine ⟨1, ?_, ?_⟩
        · intro d hd
          simp only [hs, zero_mul] at hd
          rw [coeff_one, if_neg (by omega)]
        · simp [hj, hs]
      · refine ⟨0, ?_, ?_⟩
        · intro d _; simp
        · simp only [hj, zero_mul, pow_zero, mul_zero]
          rw [hasseDeriv_eq_zero_of_lt_natDegree 1 s.1 (by simp; omega), mul_zero]
    · have hsjN : s.1 ≤ j.1 * N := by
        have h1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj
        have h2 : N ≤ j.1 * N := Nat.le_mul_of_pos_left N h1
        omega
      exact exists_poly_hasseDeriv_pow f hf_deg (j.1 * N) s.1 hsjN
  choose P hP_deg hP_eq using hexP
  -- Linear map from coefficient space `V` to equation space `W`.
  let V := (Fin I × Fin D × Fin L) → E
  let W := (r : Fin K) → Fin (I + L + r.1 * (M - 1)) → E
  let b_of : V →ₗ[E] (Fin I × Fin D → Polynomial E) :=
    { toFun := fun v ij => ∑ l : Fin L, C (v (ij.1, ij.2, l)) * X ^ l.1
      map_add' := fun v1 v2 => by
        funext ij
        rw [Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        rw [Pi.add_apply, map_add, add_mul]
      map_smul' := fun c v => by
        funext ij
        simp only [Pi.smul_apply, RingHom.id_apply, Polynomial.smul_eq_C_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc] }
  let Q_r (r : Fin K) : V →ₗ[E] Polynomial E :=
    ∑ i : Fin I, ∑ j : Fin D, ∑ s : Fin (r.1 + 1),
      (LinearMap.mulLeft E (C (γ ^ j.1) * (X - C g) ^ i.1 * f ^ (r.1 - s.1) *
        P j ⟨s.1, by omega⟩)).comp
      ((hasseDeriv (r.1 - s.1)).comp ((LinearMap.proj (i, j)).comp b_of))
  let T : V →ₗ[E] W :=
    { toFun := fun v r d => (Q_r r v).coeff d.1
      map_add' := fun v1 v2 => by funext r d; simp; rfl
      map_smul' := fun c v => by funext r d; simp [smul_eq_mul]; rfl }
  -- Check `finrank E W < finrank E V`.
  have hfin_lt : Module.finrank E W < Module.finrank E V := by
    have hV : Module.finrank E V = I * D * L := by
      dsimp only [V]
      rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_assoc]
    have hW : Module.finrank E W = ∑ r : Fin K, (I + L + r.1 * (M - 1)) := by
      dsimp only [W]
      rw [Module.finrank_pi_fintype]
      apply Finset.sum_congr rfl
      intro r _
      rw [Module.finrank_fin_fun]
    rw [hV, hW]
    have hsum_eq : 2 * ∑ r : Fin K, (I + L + r.1 * (M - 1)) =
        2 * K * (I + L) + K * (K - 1) * (M - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun r => I + L + r * (M - 1))]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.sum_mul, mul_add, ← mul_assoc, mul_comm 2 K, ← mul_assoc]
      congr 1
      have htri : (∑ r ∈ Finset.range K, r) * 2 = K * (K - 1) := by
        rw [Finset.sum_range_id_mul_two]
      calc (2 * ∑ r ∈ Finset.range K, r) * (M - 1)
          = ((∑ r ∈ Finset.range K, r) * 2) * (M - 1) := by ring
        _ = K * (K - 1) * (M - 1) := by rw [htri]
    have hID : K + (M + 1) * D ≤ I * D := by
      have hdiv : K ≤ (K / D) * D + D := by
        have := Nat.div_add_mod K D
        have := Nat.mod_lt K hD_pos
        nlinarith only [this, Nat.div_add_mod K D]
      dsimp only [I]
      nlinarith only [hdiv]
    have hV_lb : K * L + (M + 1) * (Q - 1) ≤ I * D * L := by
      calc K * L + (M + 1) * (Q - 1)
          = K * L + (M + 1) * (D * N) := by rw [hDN]
        _ = (K + (M + 1) * D) * L := by ring
        _ ≤ (I * D) * L := Nat.mul_le_mul_right L hID
    have hI_ub : I ≤ K + M + 2 := by
      have : K / D ≤ K := Nat.div_le_self K D
      dsimp only [I]
      omega
    have h2 : 2 * ∑ r : Fin K, (I + L + r.1 * (M - 1)) < 2 * (I * D * L) := by
      rw [hsum_eq]
      have hK1 : K * (K - 1) ≤ K ^ 2 := by
        calc K * (K - 1) ≤ K * K := Nat.mul_le_mul_left K (Nat.sub_le K 1)
          _ = K ^ 2 := by ring
      have hM1 : K * (K - 1) * (M - 1) ≤ K ^ 2 * (M - 1) := Nat.mul_le_mul_right _ hK1
      have hM_sub : K ^ 2 * (M - 1) + K ^ 2 = K ^ 2 * M := by
        cases M with
        | zero => omega
        | succ M' => simp only [Nat.add_sub_cancel]; ring
      have hKI : 2 * K * I ≤ 2 * K ^ 2 + (2 * M + 4) * K := by
        calc 2 * K * I ≤ 2 * K * (K + M + 2) := Nat.mul_le_mul_left (2 * K) hI_ub
          _ = 2 * K ^ 2 + (2 * M + 4) * K := by ring
      have h4K : (2 * M + 4) * K + 2 * (M + 1) < (M + 1) * K ^ 2 := by
        have hK4sq : 4 * K ≤ K ^ 2 := by nlinarith only [hK_ge4]
        have h1 : (M + 1) * (4 * K) ≤ (M + 1) * K ^ 2 := Nat.mul_le_mul_left (M + 1) hK4sq
        have h2 : (2 * M + 4) * K + 2 * (M + 1) < (M + 1) * (4 * K) := by
          nlinarith only [hK_ge4, hM_pos]
        omega
      have hQsub : (M + 1) * (Q - 1) + (M + 1) = (M + 1) * K ^ 2 := by
        have hQeq : Q = K ^ 2 := rfl
        have hQ1 : (Q - 1) + 1 = K ^ 2 := by rw [← hQeq]; exact Nat.sub_add_cancel hQ_pos
        calc (M + 1) * (Q - 1) + (M + 1) = (M + 1) * ((Q - 1) + 1) := by ring
          _ = (M + 1) * K ^ 2 := by rw [hQ1]
      have hQsub2 : 2 * ((M + 1) * (Q - 1)) + 2 * (M + 1) = 2 * ((M + 1) * K ^ 2) := by
        have := congrArg (2 * ·) hQsub; linarith
      have hLHS_le : 2 * K * (I + L) + K * (K - 1) * (M - 1) ≤
          2 * (K * L) + (M + 1) * K ^ 2 + (2 * M + 4) * K := by
        have h1 : 2 * K * (I + L) = 2 * K * I + 2 * (K * L) := by ring
        have h2 : 2 * K ^ 2 + K ^ 2 * (M - 1) = (M + 1) * K ^ 2 := by
          have : (M + 1) * K ^ 2 = K ^ 2 * M + K ^ 2 := by ring
          omega
        omega
      have hRHS_ge : 2 * (K * L) + 2 * ((M + 1) * (Q - 1)) ≤ 2 * (I * D * L) := by
        have := Nat.mul_le_mul_left 2 hV_lb
        linarith
      omega
    omega
  -- Obtain nonzero `v ∈ ker T`.
  have hnot_inj : ¬ Function.Injective T := by
    intro hinj
    have := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨v, hv_ne, hv_ker⟩ : ∃ v : V, v ≠ 0 ∧ T v = 0 := by
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    obtain ⟨v, hv0, hvne⟩ := hnot_inj
    exact ⟨v, hvne, hv0⟩
  -- Check that `Q_r r v = 0` for all `r : Fin K`.
  have hQr_deg : ∀ (r : Fin K) (d : ℕ), I + L + r.1 * (M - 1) ≤ d → (Q_r r v).coeff d = 0 := by
    intro r d hd
    dsimp only [Q_r]
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.proj_apply, LinearMap.mulLeft_apply, finsetSum_coeff]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    apply Finset.sum_eq_zero; intro s _
    by_cases hzero : hasseDeriv (r.1 - s.1) (b_of v (i, j)) = 0
    · simp [hzero]
    · have hb_deg' : (b_of v (i, j)).natDegree < L := by
        by_contra hge
        push Not at hge
        have hcoeff0 : ∀ n, L ≤ n → (b_of v (i, j)).coeff n = 0 := by
          intro n hn
          simp only [b_of, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff]
          apply Finset.sum_eq_zero
          intro l _
          rw [coeff_C_mul_X_pow, if_neg (by omega)]
        have hbne : b_of v (i, j) ≠ 0 := by
          intro h0; simp [h0] at hzero
        exact leadingCoeff_ne_zero.mpr hbne (hcoeff0 _ hge)
      have hhd_rs : r.1 - s.1 ≤ (b_of v (i, j)).natDegree := by
        by_contra hlt'
        push Not at hlt'
        exact hzero (hasseDeriv_eq_zero_of_lt_natDegree _ _ hlt')
      have hhd_deg : (hasseDeriv (r.1 - s.1) (b_of v (i, j))).natDegree ≤
          (b_of v (i, j)).natDegree - (r.1 - s.1) := by
        apply natDegree_le_of_coeff_zero
        intro n hn
        rw [hasseDeriv_coeff]
        have hlt : (b_of v (i, j)).natDegree < n + (r.1 - s.1) := by omega
        rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      have hP_natDeg : (P j ⟨s.1, by omega⟩).natDegree ≤ s.1 * (M - 1) :=
        natDegree_le_of_coeff_zero (hP_deg j ⟨s.1, by omega⟩)
      have hprod_deg : (C (γ ^ j.1) * (X - C g) ^ i.1 * f ^ (r.1 - s.1) *
          P j ⟨s.1, by omega⟩ * hasseDeriv (r.1 - s.1) (b_of v (i, j))).natDegree < d := by
        have h1 : (C (γ ^ j.1) * (X - C g) ^ i.1).natDegree ≤ i.1 := by
          refine le_trans natDegree_mul_le ?_
          rw [natDegree_C, zero_add]
          exact le_trans natDegree_pow_le (by simp)
        have h2 : (f ^ (r.1 - s.1)).natDegree ≤ (r.1 - s.1) * M :=
          le_trans natDegree_pow_le (Nat.mul_le_mul_left _ hf_deg)
        have h3 := natDegree_mul_le (p := C (γ ^ j.1) * (X - C g) ^ i.1 * f ^ (r.1 - s.1) * P j ⟨s.1, by omega⟩)
          (q := hasseDeriv (r.1 - s.1) (b_of v (i, j)))
        have h4 := natDegree_mul_le (p := C (γ ^ j.1) * (X - C g) ^ i.1 * f ^ (r.1 - s.1)) (q := P j ⟨s.1, by omega⟩)
        have h5 := natDegree_mul_le (p := C (γ ^ j.1) * (X - C g) ^ i.1) (q := f ^ (r.1 - s.1))
        have hM_id : (r.1 - s.1) * M + s.1 * (M - 1) = r.1 * (M - 1) + (r.1 - s.1) := by
          cases M with
          | zero => omega
          | succ M' =>
            simp only [Nat.add_sub_cancel]
            have hsr : s.1 ≤ r.1 := Nat.lt_succ_iff.mp s.2
            zify [hsr]
            ring
        omega
      exact coeff_eq_zero_of_natDegree_lt hprod_deg
  have hQr_zero : ∀ r : Fin K, Q_r r v = 0 := by
    intro r
    apply Polynomial.ext
    intro d
    rw [coeff_zero]
    by_cases hd : d < I + L + r.1 * (M - 1)
    · have := congrFun (congrFun hv_ker r) ⟨d, hd⟩
      exact this
    · push Not at hd
      exact hQr_deg r d hd
  -- Define `Φ` and show `Φ ≠ 0`.
  let Φ : Polynomial E :=
    ∑ ij : Fin I × Fin D, b_of v ij * (X - C g) ^ (ij.1.1 * Q) * f ^ (ij.2.1 * N)
  have hΦ_ne : Φ ≠ 0 := by
    apply stepanov_phi_ne_zero (le_refl N) hDN1 f g hf_ne hg_mult (b_of v)
    · intro ij d hd
      simp only [b_of, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro l _
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
    · by_contra hall
      push Not at hall
      apply hv_ne
      funext ⟨i, j, l⟩
      have h0 : (b_of v (i, j)).coeff l.1 = 0 := by rw [hall (i, j), coeff_zero]
      simp only [b_of, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff] at h0
      rw [Finset.sum_eq_single l] at h0
      · simp only [coeff_C_mul_X_pow, ↓reduceIte] at h0
        exact h0
      · intro l' _ hl'
        rw [coeff_C_mul_X_pow, if_neg (fun h => hl' (Fin.ext h.symm))]
      · intro hl; exact absurd (Finset.mem_univ l) hl
  -- Every `x ∈ E` satisfies `x^Q = x`.
  have hx_pow_Q : ∀ x : E, x ^ (p ^ e) = x := by
    intro x
    rw [← hpow, ← hQ]
    exact FiniteField.pow_card x
  -- Every `x ∈ S` has `(X - C x)^K ∣ Φ`.
  let S := Finset.univ.filter (fun x : E => f.eval x ^ N = γ)
  have hS_mult : ∀ x ∈ S, K ≤ Φ.roots.count x := by
    intro x hx
    have hfxN : f.eval x ^ N = γ := (Finset.mem_filter.mp hx).2
    have hfx_ne : f.eval x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hfxN
      exact hγ hfxN.symm
    have hderiv0 : ∀ r : ℕ, r < K → eval x (hasseDeriv r Φ) = 0 := by
      intro r hr
      have hmul : f.eval x ^ r * eval x (hasseDeriv r Φ) = (Q_r ⟨r, hr⟩ v).eval x := by
        dsimp only [Φ, Q_r]
        rw [map_sum, eval_finsetSum, Finset.mul_sum]
        rw [Fintype.sum_prod_type]
        simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.proj_apply, LinearMap.mulLeft_apply, eval_finsetSum]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        have hrw1 : b_of v (i, j) * (X - C g) ^ (i.1 * Q) * f ^ (j.1 * N) =
            (b_of v (i, j) * f ^ (j.1 * N)) * (X - C g) ^ (i.1 * p ^ e) := by
          rw [hpow]; ring
        rw [hrw1, eval_hasseDeriv_mul_X_sub_C_pow_Q _ g x i.1 r (hx_pow_Q x) (hx_pow_Q g) (by omega)]
        rw [hasseDeriv_mul, eval_finsetSum, Finset.mul_sum, Finset.mul_sum]
        have hanti : ∑ ab ∈ HasAntidiagonal.antidiagonal r,
            f.eval x ^ r * ((x - g) ^ i.1 * eval x (hasseDeriv ab.1 (b_of v (i, j)) * hasseDeriv ab.2 (f ^ (j.1 * N)))) =
            ∑ s : Fin (r + 1),
              f.eval x ^ r * ((x - g) ^ i.1 * eval x (hasseDeriv (r - s.1) (b_of v (i, j)) * hasseDeriv s.1 (f ^ (j.1 * N)))) := by
          rw [← Finset.Nat.sum_antidiagonal_swap (f := fun ab =>
            f.eval x ^ r * ((x - g) ^ i.1 * eval x (hasseDeriv ab.1 (b_of v (i, j)) * hasseDeriv ab.2 (f ^ (j.1 * N)))))]
          simp only [Prod.fst_swap, Prod.snd_swap]
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
            f.eval x ^ r * ((x - g) ^ i.1 * eval x (hasseDeriv b (b_of v (i, j)) * hasseDeriv a (f ^ (j.1 * N)))))]
          rw [← Fin.sum_univ_eq_sum_range]
        rw [hanti]
        apply Finset.sum_congr rfl
        intro s _
        have hPs := congrArg (eval x) (hP_eq j ⟨s.1, by omega⟩)
        simp only [eval_mul, eval_pow] at hPs
        have hpow_split : f.eval x ^ r = f.eval x ^ (r - s.1) * f.eval x ^ s.1 := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp s.2)]
        have hfxjN : f.eval x ^ (j.1 * N) = γ ^ j.1 := by
          rw [mul_comm, pow_mul, hfxN]
        simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
        calc f.eval x ^ r * ((x - g) ^ i.1 *
              (eval x (hasseDeriv (r - s.1) (b_of v (i, j))) * eval x (hasseDeriv s.1 (f ^ (j.1 * N)))))
            = (x - g) ^ i.1 * f.eval x ^ (r - s.1) *
              (f.eval x ^ s.1 * eval x (hasseDeriv s.1 (f ^ (j.1 * N)))) *
              eval x (hasseDeriv (r - s.1) (b_of v (i, j))) := by rw [hpow_split]; ring
          _ = (x - g) ^ i.1 * f.eval x ^ (r - s.1) *
              (f.eval x ^ (j.1 * N) * eval x (P j ⟨s.1, by omega⟩)) *
              eval x (hasseDeriv (r - s.1) (b_of v (i, j))) := by rw [hPs]
          _ = γ ^ j.1 * (x - g) ^ i.1 * f.eval x ^ (r - s.1) *
              eval x (P j ⟨s.1, by omega⟩) *
              eval x (hasseDeriv (r - s.1) (b_of v (i, j))) := by rw [hfxjN]; ring
      rw [hQr_zero ⟨r, hr⟩, eval_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero r hfx_ne)
    have hdvd : (X - C x) ^ K ∣ Φ := by
      rw [X_sub_C_pow_dvd_iff]
      rw [X_pow_dvd_iff]
      intro r hr
      have : (Φ.comp (X + C x)).coeff r = (taylor x Φ).coeff r := by rw [taylor_apply]
      rw [this, taylor_coeff]
      exact hderiv0 r hr
    rw [count_roots]
    exact (le_rootMultiplicity_iff hΦ_ne).mpr hdvd
  -- Sum multiplicities ≤ `Φ.natDegree`.
  have hcard_le : S.card * K ≤ Φ.natDegree := by
    calc S.card * K
        = ∑ _x ∈ S, K := by simp
      _ ≤ ∑ x ∈ S, Φ.roots.count x := Finset.sum_le_sum hS_mult
      _ ≤ Φ.roots.card := by
          have : ∑ x ∈ S, Φ.roots.count x ≤ ∑ x ∈ Φ.roots.toFinset, Φ.roots.count x := by
            calc ∑ x ∈ S, Φ.roots.count x
                = ∑ x ∈ S ∩ Φ.roots.toFinset, Φ.roots.count x := by
                  symm
                  apply Finset.sum_subset Finset.inter_subset_left
                  intro x _ hxnot
                  rw [Finset.mem_inter, not_and] at hxnot
                  have : x ∉ Φ.roots := by
                    intro hmem
                    exact hxnot (by assumption) (Multiset.mem_toFinset.mpr hmem)
                  exact Multiset.count_eq_zero.mpr this
              _ ≤ ∑ x ∈ Φ.roots.toFinset, Φ.roots.count x :=
                  Finset.sum_le_sum_of_subset Finset.inter_subset_right
          exact le_trans this (le_of_eq (Multiset.toFinset_sum_count_eq Φ.roots))
      _ ≤ Φ.natDegree := card_roots' Φ
  -- Bound `Φ.natDegree`.
  have hΦ_deg : Φ.natDegree ≤ L + (I - 1) * Q + D * N * M := by
    dsimp only [Φ]
    apply natDegree_sum_le_of_forall_le
    intro ⟨i, j⟩ _
    have hb_deg' : (b_of v (i, j)).natDegree ≤ L := by
      apply natDegree_le_of_coeff_zero
      intro n hn
      simp only [b_of, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro l _
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
    have h1 : ((X - C g) ^ (i.1 * Q)).natDegree ≤ (I - 1) * Q := by
      refine le_trans natDegree_pow_le ?_
      rw [natDegree_X_sub_C, mul_one]
      exact Nat.mul_le_mul_right Q (Nat.le_sub_one_of_lt i.2)
    have h2 : (f ^ (j.1 * N)).natDegree ≤ D * N * M := by
      refine le_trans natDegree_pow_le ?_
      have hjD : j.1 ≤ D := le_of_lt j.2
      calc j.1 * N * f.natDegree ≤ j.1 * N * M := Nat.mul_le_mul_left _ hf_deg
        _ ≤ D * N * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_right N hjD)
    have h3 := natDegree_mul_le (p := b_of v (i, j) * (X - C g) ^ (i.1 * Q)) (q := f ^ (j.1 * N))
    have h4 := natDegree_mul_le (p := b_of v (i, j)) (q := (X - C g) ^ (i.1 * Q))
    dsimp only
    omega
  -- Final arithmetic in `ℝ`.
  have hnat : S.card * K * D ≤ K * Q + (2 * M + 2) * D * Q := by
    have hdiv : (K / D) * D ≤ K := Nat.div_mul_le_self K D
    have hI1 : (I - 1) * D ≤ K + (M + 1) * D := by
      have hIeq : I - 1 = K / D + M + 1 := rfl
      rw [hIeq]
      nlinarith only [hdiv]
    have hDNQ : D * N ≤ Q := by omega
    have hLD : L * D ≤ Q := by rw [mul_comm]; exact hDNQ
    have hmul1 : ((I - 1) * D) * Q ≤ (K + (M + 1) * D) * Q := Nat.mul_le_mul_right Q hI1
    have hmul2 : (D * N) * (D * M) ≤ Q * (D * M) := Nat.mul_le_mul_right (D * M) hDNQ
    calc S.card * K * D
        ≤ Φ.natDegree * D := Nat.mul_le_mul_right D hcard_le
      _ ≤ (L + (I - 1) * Q + D * N * M) * D := Nat.mul_le_mul_right D hΦ_deg
      _ = L * D + ((I - 1) * D) * Q + (D * N) * (D * M) := by ring
      _ ≤ Q + (K + (M + 1) * D) * Q + Q * (D * M) := by omega
      _ = Q + K * Q + (2 * M + 1) * D * Q := by ring
      _ ≤ K * Q + (2 * M + 2) * D * Q := by
            have h1 : Q ≤ D * Q := Nat.le_mul_of_pos_left Q hD_pos
            nlinarith only [h1]
  have hreal : (S.card : ℝ) * (K : ℝ) * (D : ℝ) ≤
      (K : ℝ) * (Q : ℝ) + (2 * M + 2 : ℝ) * (D : ℝ) * (Q : ℝ) := by
    exact_mod_cast hnat
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hKD_pos : (0 : ℝ) < (K : ℝ) * (D : ℝ) := mul_pos hK_pos_r hD_pos_r
  have hgoal : (S.card : ℝ) * ((K : ℝ) * (D : ℝ)) ≤
      ((K_sq ^ 2 : ℝ) / (D : ℝ) + (2 * M + 2 : ℝ) * (K_sq : ℝ)) * ((K : ℝ) * (D : ℝ)) := by
    have hQ_eq : (Q : ℝ) = (K_sq : ℝ) ^ 2 := by dsimp only [Q]; push_cast; ring
    have h1 : ((K_sq ^ 2 : ℝ) / (D : ℝ) + (2 * M + 2 : ℝ) * (K_sq : ℝ)) * ((K : ℝ) * (D : ℝ)) =
        (K : ℝ) * (Q : ℝ) + (2 * M + 2 : ℝ) * (D : ℝ) * (Q : ℝ) := by
      field_simp [ne_of_gt hD_pos_r]
      rw [hQ_eq]; dsimp only [K]; ring
    rw [h1]
    linarith
  exact le_of_mul_le_mul_right hgoal hKD_pos

end Stepanov

end Green84Proof

-- ===== /tmp/v3s4_84_s2.lean =====
namespace Green84Proof

section EulerNewton

/-- Truncated multiplication lemma: if `A` and `B` agree up to degree `n`, then `C * A` and `C * B` agree at `n`. -/
lemma coeff_mul_congr_right {A B P : Polynomial ℂ} {n : ℕ}
    (h : ∀ u ≤ n, A.coeff u = B.coeff u) :
    (P * A).coeff n = (P * B).coeff n := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro ⟨i, j⟩ hij
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  rw [h j (by omega)]

lemma coeff_mul_congr_left {A B P : Polynomial ℂ} {n : ℕ}
    (h : ∀ u ≤ n, A.coeff u = B.coeff u) :
    (A * P).coeff n = (B * P).coeff n := by
  rw [mul_comm A P, mul_comm B P]
  exact coeff_mul_congr_right h

/-- Geometric truncation: `(1 - C c * X^k) * ∑_{r ≤ m} C (c^r) * X^(r*k) = 1 - C (c^(m+1)) * X^((m+1)*k)`. -/
lemma one_sub_mul_geom (c : ℂ) (k m : ℕ) :
    (1 - C c * X ^ k) * (∑ r ∈ Finset.range (m + 1), C (c ^ r) * X ^ (r * k)) =
      1 - C (c ^ (m + 1)) * X ^ ((m + 1) * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hterm : (1 - C c * X ^ k) * (C (c ^ (m + 1)) * X ^ ((m + 1) * k)) =
        C (c ^ (m + 1)) * X ^ ((m + 1) * k) - C (c ^ (m + 2)) * X ^ ((m + 2) * k) := by
      have hc : C (c ^ (m + 2)) = C c * C (c ^ (m + 1)) := by
        rw [← map_mul, pow_succ']
      have hx : (X : Polynomial ℂ) ^ ((m + 2) * k) = X ^ k * X ^ ((m + 1) * k) := by
        rw [← pow_add]; congr 1; ring
      rw [hc, hx]
      ring
    rw [hterm]
    ring

/-- Truncated Euler-product Newton identity purely in `Polynomial ℂ`. -/
lemma poly_euler_newton {ι : Type*} (S : Finset ι) (d : ι → ℕ) (hd : ∀ i ∈ S, 1 ≤ d i)
    (α : ι → ℂ) (ω₁ ω₂ : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hprod : ∀ n ≤ m,
      ((1 - C ω₁ * X) * (1 - C ω₂ * X) * ∏ i ∈ S, (1 - C (α i) * X ^ d i)).coeff n =
        if n = 0 then 1 else 0) :
    -(ω₁ ^ m + ω₂ ^ m) =
      ∑ i ∈ S.filter (fun i => d i ∣ m), (d i : ℂ) * (α i) ^ (m / d i) := by
  let geom (c : ℂ) (k : ℕ) : Polynomial ℂ :=
    ∑ r ∈ Finset.range (m + 1), C (c ^ r) * X ^ (r * k)
  let logTerm (c : ℂ) (k : ℕ) : Polynomial ℂ :=
    -(C ((k : ℂ) * c) * X ^ (k - 1)) * geom c k
  have hinv : ∀ (c : ℂ) (k : ℕ), 1 ≤ k → ∀ n ≤ m,
      ((1 - C c * X ^ k) * geom c k).coeff n = if n = 0 then 1 else 0 := by
    intro c k hk n hn
    dsimp only [geom]
    rw [one_sub_mul_geom, coeff_sub, coeff_one, coeff_C_mul_X_pow]
    have hne : n ≠ (m + 1) * k := by
      have : m + 1 ≤ (m + 1) * k := Nat.le_mul_of_pos_right (m + 1) hk
      omega
    rw [if_neg hne, sub_zero]
  have hderiv_factor : ∀ (c : ℂ) (k : ℕ), 1 ≤ k →
      derivative (1 - C c * X ^ k) = -(C ((k : ℂ) * c) * X ^ (k - 1)) := by
    intro c k hk
    simp only [derivative_sub, derivative_one, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X_pow, zero_sub]
    rw [map_mul, map_natCast]
    ring
  -- General product log-derivative identity modulo `X^m`.
  have hlog_prod : ∀ (J : Finset (Fin 2 ⊕ ι)) (c : (Fin 2 ⊕ ι) → ℂ) (k : (Fin 2 ⊕ ι) → ℕ),
      (∀ j ∈ J, 1 ≤ k j) →
      ∀ n < m,
        ((∏ j ∈ J, (1 - C (c j) * X ^ k j)) * ∑ j ∈ J, logTerm (c j) (k j)).coeff n =
          (derivative (∏ j ∈ J, (1 - C (c j) * X ^ k j))).coeff n := by
    intro J c k hk
    induction J using Finset.induction_on with
    | empty =>
      intro n _
      simp
    | @insert a J' ha ih =>
      intro n hn
      have hka : 1 ≤ k a := hk a (Finset.mem_insert_self a J')
      have hkJ' : ∀ j ∈ J', 1 ≤ k j := fun j hj => hk j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert ha, Finset.sum_insert ha, derivative_mul, mul_add, coeff_add, coeff_add]
      congr 1
      · -- First term: `((1 - c_a X^k_a) * Q') * logTerm a` vs `derivative(1 - c_a X^k_a) * Q'`
        set Q' := ∏ j ∈ J', (1 - C (c j) * X ^ k j)
        have h1 : (1 - C (c a) * X ^ k a) * Q' * logTerm (c a) (k a) =
            ((1 - C (c a) * X ^ k a) * geom (c a) (k a)) *
              (derivative (1 - C (c a) * X ^ k a) * Q') := by
          dsimp only [logTerm]
          rw [hderiv_factor (c a) (k a) hka]
          ring
        rw [h1]
        have h2 := coeff_mul_congr_left (A := (1 - C (c a) * X ^ k a) * geom (c a) (k a))
          (B := 1) (P := derivative (1 - C (c a) * X ^ k a) * Q') (n := n)
          (fun u hu => by
            rw [hinv (c a) (k a) hka u (by omega), coeff_one])
        rw [h2, one_mul]
      · -- Second term: `((1 - c_a X^k_a) * Q') * ∑_{J'} logTerm` vs `(1 - c_a X^k_a) * derivative Q'`
        rw [mul_assoc]
        exact coeff_mul_congr_right (fun u hu => ih hkJ' u (by omega))
  -- Apply `hlog_prod` to `J = Sum (Fin 2) ι`.
  let J : Finset (Fin 2 ⊕ ι) :=
    Finset.univ.image Sum.inl ∪ S.image Sum.inr
  let cJ : Fin 2 ⊕ ι → ℂ
    | Sum.inl 0 => ω₁
    | Sum.inl 1 => ω₂
    | Sum.inr i => α i
  let kJ : Fin 2 ⊕ ι → ℕ
    | Sum.inl _ => 1
    | Sum.inr i => d i
  have hkJ : ∀ j ∈ J, 1 ≤ kJ j := by
    intro j hj
    rcases Finset.mem_union.mp hj with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
      simp [kJ]
    · rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
      exact hd i hi
  have hdisj : Disjoint (Finset.univ.image (Sum.inl : Fin 2 → Fin 2 ⊕ ι))
      (S.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    cases h
  have hprodJ : ∏ j ∈ J, (1 - C (cJ j) * X ^ kJ j) =
      (1 - C ω₁ * X) * (1 - C ω₂ * X) * ∏ i ∈ S, (1 - C (α i) * X ^ d i) := by
    dsimp only [J]
    rw [Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]
    simp [Fin.prod_univ_two, cJ, kJ]
  have hsumJ : ∑ j ∈ J, logTerm (cJ j) (kJ j) =
      logTerm ω₁ 1 + logTerm ω₂ 1 + ∑ i ∈ S, logTerm (α i) (d i) := by
    dsimp only [J]
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
    simp [Fin.sum_univ_two, cJ, kJ]
  have hstep := hlog_prod J cJ kJ hkJ (m - 1) (by omega)
  rw [hprodJ, hsumJ] at hstep
  -- LHS of `hstep` is `(∑ logTerms).coeff (m - 1)` since `P_tot ≡ 1 (mod X^{m+1})`.
  have hlhs : (((1 - C ω₁ * X) * (1 - C ω₂ * X) * ∏ i ∈ S, (1 - C (α i) * X ^ d i)) *
      (logTerm ω₁ 1 + logTerm ω₂ 1 + ∑ i ∈ S, logTerm (α i) (d i))).coeff (m - 1) =
      (logTerm ω₁ 1 + logTerm ω₂ 1 + ∑ i ∈ S, logTerm (α i) (d i)).coeff (m - 1) := by
    have := coeff_mul_congr_left (A := (1 - C ω₁ * X) * (1 - C ω₂ * X) * ∏ i ∈ S, (1 - C (α i) * X ^ d i))
      (B := 1) (P := logTerm ω₁ 1 + logTerm ω₂ 1 + ∑ i ∈ S, logTerm (α i) (d i)) (n := m - 1)
      (fun u hu => by rw [hprod u (by omega), coeff_one])
    rw [this, one_mul]
  -- RHS of `hstep` is `0` since `m * P_tot.coeff m = 0`.
  have hrhs : (derivative ((1 - C ω₁ * X) * (1 - C ω₂ * X) *
      ∏ i ∈ S, (1 - C (α i) * X ^ d i))).coeff (m - 1) = 0 := by
    rw [coeff_derivative, show m - 1 + 1 = m by omega, hprod m (le_refl m), if_neg (by omega),
      zero_mul]
  rw [hlhs, hrhs] at hstep
  -- Evaluate `(logTerm c k).coeff (m - 1)`.
  have hlog_coeff : ∀ (c : ℂ) (k : ℕ), 1 ≤ k →
      (logTerm c k).coeff (m - 1) = if k ∣ m then -((k : ℂ) * c ^ (m / k)) else 0 := by
    intro c k hk
    dsimp only [logTerm, geom]
    rw [Finset.mul_sum, finsetSum_coeff]
    have hterm : ∀ r ∈ Finset.range (m + 1),
        (-(C ((k : ℂ) * c) * X ^ (k - 1)) * (C (c ^ r) * X ^ (r * k))).coeff (m - 1) =
          if m = (r + 1) * k then -((k : ℂ) * c ^ (r + 1)) else 0 := by
      intro r _
      have hrw : -(C ((k : ℂ) * c) * X ^ (k - 1)) * (C (c ^ r) * X ^ (r * k)) =
          C (-((k : ℂ) * c ^ (r + 1))) * X ^ ((r + 1) * k - 1) := by
        have hc : C (-((k : ℂ) * c ^ (r + 1))) = -(C (k : ℂ) * C c * C (c ^ r)) := by
          rw [pow_succ', map_neg, map_mul, map_mul]
          ring
        have hx : (X : Polynomial ℂ) ^ ((r + 1) * k - 1) = X ^ (k - 1) * X ^ (r * k) := by
          rw [← pow_add]; congr 1
          have : (r + 1) * k = k + r * k := by ring
          omega
        rw [hc, hx, map_mul]
        ring
      rw [hrw, coeff_C_mul_X_pow]
      have hiff : m - 1 = (r + 1) * k - 1 ↔ m = (r + 1) * k := by
        have hpos : 1 ≤ (r + 1) * k := Nat.mul_pos (Nat.succ_pos r) hk
        omega
      by_cases heq : m = (r + 1) * k
      · rw [if_pos (hiff.mpr heq), if_pos heq]
      · rw [if_neg (fun h => heq (hiff.mp h)), if_neg heq]
    rw [Finset.sum_congr rfl hterm]
    by_cases hdvd : k ∣ m
    · rw [if_pos hdvd]
      have hq_pos : 1 ≤ m / k := Nat.div_pos (Nat.le_of_dvd hm hdvd) hk
      have hq_mem : m / k - 1 ∈ Finset.range (m + 1) := by
        rw [Finset.mem_range]
        have : m / k ≤ m := Nat.div_le_self m k
        omega
      rw [Finset.sum_eq_single (m / k - 1)]
      · have hmul : (m / k - 1 + 1) * k = m := by
          rw [Nat.sub_add_cancel hq_pos, Nat.div_mul_cancel hdvd]
        rw [if_pos hmul.symm, Nat.sub_add_cancel hq_pos]
      · intro r _ hrne
        rw [if_neg]
        intro heq
        have : r + 1 = m / k := by
          have := congrArg (· / k) heq
          rw [Nat.mul_div_cancel _ hk] at this
          exact this.symm
        omega
      · intro hnot; exact absurd hq_mem hnot
    · rw [if_neg hdvd]
      apply Finset.sum_eq_zero
      intro r _
      rw [if_neg]
      intro heq
      exact hdvd ⟨r + 1, by linarith⟩
  rw [coeff_add, coeff_add, finsetSum_coeff, hlog_coeff ω₁ 1 (le_refl 1),
    hlog_coeff ω₂ 1 (le_refl 1)] at hstep
  simp only [one_dvd, ↓reduceIte, Nat.cast_one, one_mul, Nat.div_one] at hstep
  have hS_sum : ∑ i ∈ S, (logTerm (α i) (d i)).coeff (m - 1) =
      - ∑ i ∈ S.filter (fun i => d i ∣ m), (d i : ℂ) * (α i) ^ (m / d i) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hlog_coeff (α i) (d i) (hd i hi)]
  rw [hS_sum] at hstep
  linear_combination hstep

end EulerNewton

section GaussSum

/-- General finite-field Gauss sum modulus squared equals `|F|`. -/
lemma gauss_sum_norm_sq {F : Type*} [Field F] [Fintype F]
    (χ : F → ℂ) (hχ0 : χ 0 = 0) (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b)
    (hχ_norm : ∀ a, a ≠ 0 → ‖χ a‖ = 1) (hχ_nt : ∃ a, a ≠ 0 ∧ χ a ≠ 1)
    (ψ : F → ℂ) (hψ_add : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (hψ_norm : ∀ a, ‖ψ a‖ = 1) (hψ_nt : ∃ a, ψ a ≠ 1) :
    ‖∑ w : F, χ w * ψ w‖ ^ 2 = (Fintype.card F : ℝ) := by
  have hχ1 : χ 1 = 1 := by
    obtain ⟨a, ha0, _⟩ := hχ_nt
    have hmul := hχ_mul a 1
    rw [mul_one] at hmul
    have hne : χ a ≠ 0 := by
      intro h0
      have := hχ_norm a ha0
      rw [h0, norm_zero] at this
      norm_num at this
    exact mul_left_cancel₀ hne (by rw [← hmul, mul_one])
  have hψ0 : ψ 0 = 1 := by
    have h := hψ_add 0 0
    rw [add_zero] at h
    have hne : ψ 0 ≠ 0 := by
      intro h0
      have := hψ_norm 0
      rw [h0, norm_zero] at this
      norm_num at this
    exact mul_left_cancel₀ hne (by rw [← h, mul_one])
  have hχ_star : ∀ a : F, a ≠ 0 → star (χ a) = χ a⁻¹ := by
    intro a ha
    have hmul : χ a * χ a⁻¹ = 1 := by rw [← hχ_mul, mul_inv_cancel₀ ha, hχ1]
    have hns : χ a * star (χ a) = 1 := by
      change χ a * starRingEnd ℂ (χ a) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ_norm a ha]
      norm_num
    have hne : χ a ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    exact mul_left_cancel₀ hne (by rw [hns, hmul])
  have hψ_star : ∀ a : F, star (ψ a) = ψ (-a) := by
    intro a
    have hmul : ψ a * ψ (-a) = 1 := by rw [← hψ_add, add_neg_cancel, hψ0]
    have hns : ψ a * star (ψ a) = 1 := by
      change ψ a * starRingEnd ℂ (ψ a) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hψ_norm a]
      norm_num
    have hne : ψ a ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    exact mul_left_cancel₀ hne (by rw [hns, hmul])
  have hsum_χ : ∑ a : F, χ a = 0 := by
    obtain ⟨a₀, ha₀, hχa₀⟩ := hχ_nt
    have hshift : χ a₀ * ∑ a : F, χ a = ∑ a : F, χ a := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft₀ a₀ ha₀) _ _ (fun a => ?_)
      exact (hχ_mul a₀ a).symm
    have : (χ a₀ - 1) * ∑ a : F, χ a = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hχa₀)
  have hsum_ψ : ∀ c : F, ∑ u : F, ψ (c * u) = if c = 0 then (Fintype.card F : ℂ) else 0 := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp [hψ0]
    · rw [if_neg hc]
      obtain ⟨a₀, hψa₀⟩ := hψ_nt
      have hshift : ψ a₀ * ∑ u : F, ψ (c * u) = ∑ u : F, ψ (c * u) := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.addLeft (c⁻¹ * a₀)) _ _ (fun u => ?_)
        change ψ a₀ * ψ (c * u) = ψ (c * (c⁻¹ * a₀ + u))
        rw [mul_add, mul_inv_cancel_left₀ hc, hψ_add]
      have : (ψ a₀ - 1) * ∑ u : F, ψ (c * u) = 0 := by linear_combination hshift
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hψa₀)
  -- Expand `(∑ w, χ w * ψ w) * star (∑ u, χ u * ψ u) = Fintype.card F`.
  set G : ℂ := ∑ w : F, χ w * ψ w
  have hGsq : G * star G = (Fintype.card F : ℂ) := by
    dsimp only [G]
    rw [star_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, star_mul']
    rw [Finset.sum_comm]
    -- Drop `u = 0` term since `χ 0 = 0`.
    have hdrop0 : ∑ u : F, ∑ w : F, χ w * ψ w * (star (χ u) * star (ψ u)) =
        ∑ u ∈ Finset.univ.erase (0 : F), ∑ w : F, χ w * ψ w * (star (χ u) * star (ψ u)) := by
      symm
      apply Finset.sum_subset (Finset.erase_subset 0 Finset.univ)
      intro u _ hu
      have hu0 : u = 0 := by
        by_contra hne; exact hu (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩)
      subst hu0; simp [hχ0]
    rw [hdrop0]
    -- For each `u ≠ 0`, substitute `w = v * u`.
    have hsub : ∀ u ∈ Finset.univ.erase (0 : F),
        ∑ w : F, χ w * ψ w * (star (χ u) * star (ψ u)) =
          ∑ v : F, χ v * ψ ((v - 1) * u) := by
      intro u hu
      have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
      refine Fintype.sum_equiv (Equiv.mulRight₀ u hu0).symm _ _ (fun w => ?_)
      simp only [Equiv.mulRight₀_symm_apply]
      have h1 : χ w * star (χ u) = χ (w * u⁻¹) := by
        rw [hχ_star u hu0, ← hχ_mul]
      have h2 : ψ w * star (ψ u) = ψ ((w * u⁻¹ - 1) * u) := by
        rw [hψ_star u, ← hψ_add, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hu0, mul_one,
          sub_eq_add_neg]
      calc χ w * ψ w * (star (χ u) * star (ψ u))
          = (χ w * star (χ u)) * (ψ w * star (ψ u)) := by ring
        _ = χ (w * u⁻¹) * ψ ((w * u⁻¹ - 1) * u) := by rw [h1, h2]
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
    -- Inner sum over `u ≠ 0` of `ψ ((v - 1) * u)` is `(if v = 1 then card F else 0) - 1`.
    have hinner : ∀ v : F,
        ∑ u ∈ Finset.univ.erase (0 : F), χ v * ψ ((v - 1) * u) =
          χ v * ((if v = 1 then (Fintype.card F : ℂ) else 0) - 1) := by
      intro v
      rw [← Finset.mul_sum]
      congr 1
      have hfull := hsum_ψ (v - 1)
      have hsplit := Finset.add_sum_erase Finset.univ (fun u : F => ψ ((v - 1) * u)) (Finset.mem_univ (0 : F))
      rw [mul_zero, hψ0] at hsplit
      have hv_iff : v - 1 = 0 ↔ v = 1 := sub_eq_zero
      simp only [hv_iff] at hfull
      rw [hfull] at hsplit
      linear_combination hsplit
    rw [Finset.sum_congr rfl (fun v _ => hinner v)]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_χ, sub_zero, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (1 : F)]
    simp [hχ1]
  have hnorm : ((‖G‖ ^ 2 : ℝ) : ℂ) = (Fintype.card F : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    exact hGsq
  exact_mod_cast hnorm

/-- Power-sum bound implies Weil root bound: if `‖ω₁ * ω₂‖ = p` and `‖ω₁^(6k) + ω₂^(6k)‖ ≤ C * p^(3k)`
for all `k ≥ K₀`, then `‖ω₁ + ω₂‖ ≤ 2 * √p`. -/
lemma power_sum_to_weil_bound {ω₁ ω₂ : ℂ} {p : ℕ} (hp : 1 ≤ p)
    (hprod : ‖ω₁ * ω₂‖ = (p : ℝ))
    (C : ℝ) (K₀ : ℕ)
    (hpow : ∀ k : ℕ, K₀ ≤ k → ‖ω₁ ^ (6 * k) + ω₂ ^ (6 * k)‖ ≤ C * ((p : ℝ) ^ (3 * k))) :
    ‖ω₁ + ω₂‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hle_sqrt : ∀ z w : ℂ, ‖z * w‖ = (p : ℝ) →
      (∀ k, K₀ ≤ k → ‖z ^ (6 * k) + w ^ (6 * k)‖ ≤ C * ((p : ℝ) ^ (3 * k))) →
      ‖z‖ ≤ Real.sqrt (p : ℝ) := by
    intro z w hzw hzw_pow
    by_contra hgt
    push Not at hgt
    have hz_pos : 0 < ‖z‖ := lt_trans hsqrt_pos hgt
    have hmul_norm : ‖z‖ * ‖w‖ = (p : ℝ) := by simpa [norm_mul] using hzw
    have hw_lt : ‖w‖ < Real.sqrt (p : ℝ) := by
      have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hp_pos)
      nlinarith
    have hratio_gt : 1 < ‖z‖ / Real.sqrt (p : ℝ) := (one_lt_div hsqrt_pos).mpr hgt
    have hratio_w : ‖w‖ / Real.sqrt (p : ℝ) < 1 := (div_lt_one hsqrt_pos).mpr hw_lt
    -- For large `k`, `(‖z‖ / √p)^(6k) > C + 1` while `(‖w‖ / √p)^(6k) ≤ 1`, contradicting `hzw_pow`.
    have hpow_unb : ∀ M : ℝ, ∃ k : ℕ, K₀ ≤ k ∧ M < (‖z‖ / Real.sqrt (p : ℝ)) ^ (6 * k) := by
      intro M
      set r := ‖z‖ / Real.sqrt (p : ℝ) - 1
      have hr : 0 < r := sub_pos.mpr hratio_gt
      obtain ⟨n, hn⟩ := exists_nat_gt (max M 0 / r)
      refine ⟨max K₀ n, le_max_left _ _, ?_⟩
      have h1 : 1 + ((6 * max K₀ n : ℕ) : ℝ) * r ≤ (1 + r) ^ (6 * max K₀ n) :=
        one_add_mul_le_pow (by linarith) _
      have hr1 : 1 + r = ‖z‖ / Real.sqrt (p : ℝ) := by dsimp only [r]; ring
      rw [hr1] at h1
      have hnr : max M 0 < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn
      have hle_n : (n : ℝ) ≤ ((6 * max K₀ n : ℕ) : ℝ) := by
        exact_mod_cast (by have := le_max_right K₀ n; omega : n ≤ 6 * max K₀ n)
      have : max M 0 < ((6 * max K₀ n : ℕ) : ℝ) * r :=
        lt_of_lt_of_le hnr (mul_le_mul_of_nonneg_right hle_n (le_of_lt hr))
      linarith [le_max_left M 0]
    obtain ⟨k, hk, hbig⟩ := hpow_unb (max C 0 + 2)
    have h1 := hzw_pow k hk
    have htri : ‖z‖ ^ (6 * k) - ‖w‖ ^ (6 * k) ≤ ‖z ^ (6 * k) + w ^ (6 * k)‖ := by
      have := norm_sub_norm_le (z ^ (6 * k)) (-(w ^ (6 * k)))
      simpa [norm_pow] using this
    have hp3k : (Real.sqrt (p : ℝ)) ^ (6 * k) = (p : ℝ) ^ (3 * k) := by
      rw [show 6 * k = 2 * (3 * k) by ring, pow_mul, Real.sq_sqrt (le_of_lt hp_pos)]
    have hdiv_pos : 0 < (p : ℝ) ^ (3 * k) := pow_pos hp_pos (3 * k)
    have h2 : (‖z‖ / Real.sqrt (p : ℝ)) ^ (6 * k) - (‖w‖ / Real.sqrt (p : ℝ)) ^ (6 * k) ≤ C := by
      rw [div_pow, div_pow, hp3k, ← sub_div, div_le_iff₀ hdiv_pos]
      exact le_trans htri h1
    have hw_pow_le : (‖w‖ / Real.sqrt (p : ℝ)) ^ (6 * k) ≤ 1 :=
      pow_le_one₀ (div_nonneg (norm_nonneg w) (le_of_lt hsqrt_pos)) (le_of_lt hratio_w)
    linarith [le_max_left C 0]
  have h1 : ‖ω₁‖ ≤ Real.sqrt (p : ℝ) := hle_sqrt ω₁ ω₂ hprod hpow
  have h2 : ‖ω₂‖ ≤ Real.sqrt (p : ℝ) :=
    hle_sqrt ω₂ ω₁ (by rw [mul_comm]; exact hprod) (fun k hk => by rw [add_comm]; exact hpow k hk)
  calc ‖ω₁ + ω₂‖ ≤ ‖ω₁‖ + ‖ω₂‖ := norm_add_le ω₁ ω₂
    _ ≤ Real.sqrt (p : ℝ) + Real.sqrt (p : ℝ) := add_le_add h1 h2
    _ = 2 * Real.sqrt (p : ℝ) := by ring

end GaussSum

end Green84Proof

-- ===== /tmp/v3s4_84_s3.lean =====
namespace Green84Proof

section MonicAndEuler

variable (p : ℕ) [Fact p.Prime]

/-- The Finset of all monic polynomials over `ZMod p` of degree `n`. -/
noncomputable def monicPolys (n : ℕ) : Finset (Polynomial (ZMod p)) :=
  Finset.univ.image (fun f : Fin n → ZMod p => X ^ n + ∑ i : Fin n, C (f i) * X ^ i.1)

lemma mem_monicPolys_iff {n : ℕ} {h : Polynomial (ZMod p)} :
    h ∈ monicPolys p n ↔ h.Monic ∧ h.natDegree = n := by
  constructor
  · intro hh
    rcases Finset.mem_image.mp hh with ⟨f, _, rfl⟩
    have hsum_deg : (∑ i : Fin n, C (f i) * X ^ i.1).degree < (n : WithBot ℕ) := by
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ => by
        refine lt_of_le_of_lt (degree_mul_le _ _) ?_
        have h1 : (C (f i)).degree ≤ 0 := degree_C_le
        have h2 : ((X : Polynomial (ZMod p)) ^ i.1).degree ≤ (i.1 : WithBot ℕ) := degree_X_pow_le i.1
        have h3 : (0 : WithBot ℕ) + (i.1 : WithBot ℕ) < (n : WithBot ℕ) := by
          rw [zero_add]; exact WithBot.coe_lt_coe.mpr i.2
        exact lt_of_le_of_lt (add_le_add h1 h2) h3
    have hX : ((X : Polynomial (ZMod p)) ^ n).Monic := monic_X_pow n
    have hXdeg : ((X : Polynomial (ZMod p)) ^ n).degree = (n : WithBot ℕ) := degree_X_pow n
    have hmon : (X ^ n + ∑ i : Fin n, C (f i) * X ^ i.1).Monic := by
      rw [← hXdeg] at hsum_deg
      exact hX.add_of_left hsum_deg
    have hdeg : (X ^ n + ∑ i : Fin n, C (f i) * X ^ i.1).natDegree = n := by
      have : (X ^ n + ∑ i : Fin n, C (f i) * X ^ i.1).degree = (n : WithBot ℕ) := by
        rw [degree_add_eq_left_of_degree_lt (by rw [hXdeg]; exact hsum_deg), hXdeg]
      exact natDegree_eq_of_degree_eq_some this
    exact ⟨hmon, hdeg⟩
  · rintro ⟨hmon, hdeg⟩
    rw [monicPolys, Finset.mem_image]
    refine ⟨fun i => h.coeff i.1, Finset.mem_univ _, ?_⟩
    apply Polynomial.ext
    intro k
    rw [coeff_add, coeff_X_pow, finsetSum_coeff]
    by_cases hkn : k < n
    · rw [if_neg (by omega), zero_add]
      rw [Finset.sum_eq_single (⟨k, hkn⟩ : Fin n)]
      · simp
      · intro i _ hi
        rw [coeff_C_mul_X_pow, if_neg (fun heq => hi (Fin.ext heq.symm))]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · by_cases hkeq : k = n
      · subst hkeq
        rw [if_pos rfl]
        have hsum0 : ∑ i : Fin k, (C (h.coeff i.1) * X ^ i.1).coeff k = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [coeff_C_mul_X_pow, if_neg (by omega)]
        rw [hsum0, add_zero, ← hdeg]
        exact hmon.leadingCoeff.symm
      · rw [if_neg hkeq, zero_add]
        have hsum0 : ∑ i : Fin n, (C (h.coeff i.1) * X ^ i.1).coeff k = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [coeff_C_mul_X_pow, if_neg (by omega)]
        rw [hsum0]
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Truncated Euler product identity from unique factorization in `(ZMod p)[X]`. -/
lemma euler_product_truncation {K : Type*} [Field K] [Algebra (ZMod p) K]
    (α : K) (χ : K → ℂ) (hχ1 : χ 1 = 1) (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b)
    (hc_vanish : ∀ n ≥ 3, ∑ h ∈ monicPolys p n, χ (aeval α h) = 0)
    (m : ℕ) :
    let S := (Finset.Icc 1 m).biUnion (fun d => (monicPolys p d).filter Irreducible)
    let c (n : ℕ) : ℂ := ∑ h ∈ monicPolys p n, χ (aeval α h)
    ∀ n ≤ m,
      ((1 + C (c 1) * X + C (c 2) * X ^ 2) *
        ∏ P ∈ S, (1 - C (χ (aeval α P)) * X ^ P.natDegree)).coeff n =
      if n = 0 then 1 else 0 := by
  intro S c
  have hχ_pow : ∀ (z : K) (k : ℕ), χ (z ^ k) = χ z ^ k := by
    intro z k
    induction k with
    | zero => simp [hχ1]
    | succ k ih => rw [pow_succ, pow_succ, hχ_mul, ih]
  have hχ_prod : ∀ (s : Finset S) (f : S → K),
      χ (∏ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [hχ1]
    | @insert a s' ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, hχ_mul, ih]
  have hS_mem : ∀ P : Polynomial (ZMod p),
      P ∈ S ↔ P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ m := by
    intro P
    simp only [S, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_monicPolys_iff]
    constructor
    · rintro ⟨d, ⟨hd1, hdm⟩, ⟨hmon, hdeg⟩, hirr⟩
      exact ⟨hmon, hirr, by omega, by omega⟩
    · rintro ⟨hmon, hirr, h1, hm'⟩
      exact ⟨P.natDegree, ⟨h1, hm'⟩, ⟨hmon, rfl⟩, hirr⟩
  -- Define `geomS = ∏ P ∈ S, ∑ e ≤ m, C (χ(P(α))^e) * X^(e * deg P)`.
  let geom (a : ℂ) (k : ℕ) : Polynomial ℂ :=
    ∑ r ∈ Finset.range (m + 1), C (a ^ r) * X ^ (r * k)
  let geomS : Polynomial ℂ :=
    ∏ P ∈ S, geom (χ (aeval α P)) P.natDegree
  -- Step 1: For every `n ≤ m`, `geomS.coeff n = c n`.
  have hgeom_coeff : ∀ n ≤ m, geomS.coeff n = c n := by
    intro n hn
    -- Expand `∏ P ∈ S, ∑ r ∈ range (m + 1), ...` via `Finset.prod_sum` (on `S.attach` or `Fintype.piFinset`).
    have hexpand : geomS =
        ∑ e ∈ Fintype.piFinset (fun _ : S => Finset.range (m + 1)),
          C (∏ P : S, (χ (aeval α P.1)) ^ (e P)) * X ^ (∑ P : S, e P * P.1.natDegree) := by
      dsimp only [geomS, geom]
      rw [← Finset.prod_coe_sort S]
      rw [Finset.prod_univ_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
    rw [hexpand, finsetSum_coeff]
    -- Keep only `e` with `∑ P, e P * P.natDegree = n`.
    let E_n := (Fintype.piFinset (fun _ : S => Finset.range (m + 1))).filter
      (fun e => ∑ P : S, e P * P.1.natDegree = n)
    have hfilt : ∑ e ∈ Fintype.piFinset (fun _ : S => Finset.range (m + 1)),
        (C (∏ P : S, χ (aeval α P.1) ^ e P) * X ^ ∑ P : S, e P * P.1.natDegree).coeff n =
        ∑ e ∈ E_n, ∏ P : S, χ (aeval α P.1) ^ e P := by
      simp only [coeff_C_mul_X_pow]
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext e; simp only [E_n, Finset.mem_filter, eq_comm]
      · intro e _; rfl
    rw [hfilt]
    -- Bijection `E_n ↔ monicPolys p n` via `e ↦ ∏ P : S, P.1 ^ (e P)`.
    refine Finset.sum_bij (fun e _ => ∏ P : S, P.1 ^ (e P)) ?_ ?_ ?_ ?_
    · -- Maps `E_n` into `monicPolys p n`.
      intro e he
      rw [mem_monicPolys_iff]
      have he_deg : ∑ P : S, e P * P.1.natDegree = n := (Finset.mem_filter.mp he).2
      have hmon : (∏ P : S, P.1 ^ (e P)).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun P _ => ((hS_mem P.1).mp P.2).1.pow _)
      have hdeg : (∏ P : S, P.1 ^ (e P)).natDegree = n := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun P _ => ((hS_mem P.1).mp P.2).1.pow _)]
        rw [← he_deg]
        apply Finset.sum_congr rfl
        intro P _
        rw [((hS_mem P.1).mp P.2).1.natDegree_pow]
      exact ⟨hmon, hdeg⟩
    · -- Injectivity via `UniqueFactorizationMonoid.normalizedFactors`.
      intro e1 _ e2 _ hprod_eq
      have hnf : ∀ (e : S → ℕ) (Q : S),
          (UniqueFactorizationMonoid.normalizedFactors (∏ P : S, P.1 ^ e P)).count Q.1 = e Q := by
        intro e Q
        have hfactors_eq : UniqueFactorizationMonoid.normalizedFactors (∏ P : S, P.1 ^ e P) =
            ∑ P : S, e P • ({P.1} : Multiset (Polynomial (ZMod p))) := by
          -- Use `normalizedFactors_prod` by induction on `Finset S`.
          have hgen : ∀ (T : Finset S),
              UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ T, P.1 ^ e P) =
                ∑ P ∈ T, e P • ({P.1} : Multiset (Polynomial (ZMod p))) := by
            intro T
            induction T using Finset.induction_on with
            | empty => simp
            | @insert A T' hA ih =>
              rw [Finset.prod_insert hA, Finset.sum_insert hA]
              have hA_ne : A.1 ^ e A ≠ 0 := (((hS_mem A.1).mp A.2).1.pow _).ne_zero
              have hT_ne : (∏ P ∈ T', P.1 ^ e P) ≠ 0 :=
                (Polynomial.monic_prod_of_monic _ _ (fun P _ => ((hS_mem P.1).mp P.2).1.pow _)).ne_zero
              rw [UniqueFactorizationMonoid.normalizedFactors_mul hA_ne hT_ne, ih]
              congr 1
              rw [UniqueFactorizationMonoid.normalizedFactors_pow,
                UniqueFactorizationMonoid.normalizedFactors_irreducible ((hS_mem A.1).mp A.2).2.1,
                ((hS_mem A.1).mp A.2).1.normalize_eq_self]
          exact hgen Finset.univ
        rw [hfactors_eq, Multiset.count_sum']
        rw [Finset.sum_eq_single Q]
        · simp [Multiset.count_nsmul]
        · intro P _ hPQ
          have hne : P.1 ≠ Q.1 := fun h => hPQ (Subtype.ext h)
          rw [Multiset.count_nsmul, Multiset.count_singleton, if_neg hne.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ Q) h
      funext Q
      rw [← hnf e1 Q, ← hnf e2 Q, hprod_eq]
    · -- Surjectivity via `UniqueFactorizationMonoid.normalizedFactors`.
      intro h hh
      rw [mem_monicPolys_iff] at hh
      rcases hh with ⟨hmon, hdeg⟩
      have hh_ne : h ≠ 0 := hmon.ne_zero
      let F := UniqueFactorizationMonoid.normalizedFactors h
      have hF_mem : ∀ P ∈ F, P ∈ S := by
        intro P hP
        have hirr : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
        have hnorm : normalize P = P := UniqueFactorizationMonoid.normalize_normalized_factor P hP
        have hP_ne : P ≠ 0 := hirr.ne_zero
        have hP_mon : P.Monic := (Polynomial.normalize_eq_self_iff_monic hP_ne).mp hnorm
        have hP_dvd : P ∣ h := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
        have hP_deg1 : 1 ≤ P.natDegree := by
          by_contra hlt; push Not at hlt
          have h0 : P.natDegree = 0 := by omega
          have : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_mon h0
          rw [this] at hirr
          exact hirr.not_isUnit isUnit_one
        have hP_degm : P.natDegree ≤ m := by
          have := Polynomial.natDegree_le_of_dvd hP_dvd hh_ne
          omega
        exact (hS_mem P).mpr ⟨hP_mon, hirr, hP_deg1, hP_degm⟩
      let e : S → ℕ := fun P => F.count P.1
      have hprod_e : ∏ P : S, P.1 ^ e P = h := by
        have h1 : ∏ P : S, P.1 ^ e P = F.prod := by
          have hsupp : F.toFinset ⊆ S := fun P hP => hF_mem P (Multiset.mem_toFinset.mp hP)
          calc ∏ P : S, P.1 ^ F.count P.1
              = ∏ P ∈ S, P ^ F.count P := Finset.prod_coe_sort S (fun P => P ^ F.count P)
            _ = ∏ P ∈ F.toFinset, P ^ F.count P := by
                symm
                apply Finset.prod_subset hsupp
                intro P _ hPnot
                have : F.count P = 0 := Multiset.count_eq_zero.mpr (by
                  intro hmem; exact hPnot (Multiset.mem_toFinset.mpr hmem))
                rw [this, pow_zero]
            _ = F.prod := by
                have hmult : ∀ M : Multiset (Polynomial (ZMod p)),
                    ∏ P ∈ M.toFinset, P ^ M.count P = M.prod := by
                  intro M
                  induction M using Multiset.induction_on with
                  | empty => simp
                  | @cons a M ih =>
                    rw [Multiset.prod_cons, ← ih]
                    by_cases ha : a ∈ M
                    · have ham : a ∈ M.toFinset := Multiset.mem_toFinset.mpr ha
                      rw [Multiset.toFinset_cons, Finset.insert_eq_of_mem ham]
                      rw [← Finset.mul_prod_erase M.toFinset _ ham,
                        ← Finset.mul_prod_erase M.toFinset (fun P => P ^ M.count P) ham]
                      rw [Multiset.count_cons_self, pow_succ', mul_assoc]
                      congr 2
                      apply Finset.prod_congr rfl
                      intro P hP
                      rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hP)]
                    · have ham : a ∉ M.toFinset := fun h => ha (Multiset.mem_toFinset.mp h)
                      rw [Multiset.toFinset_cons, Finset.prod_insert ham,
                        Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha, pow_one]
                      congr 1
                      apply Finset.prod_congr rfl
                      intro P hP
                      have hne : P ≠ a := fun h => ham (h ▸ hP)
                      rw [Multiset.count_cons_of_ne hne]
                exact hmult F
        rw [h1, UniqueFactorizationMonoid.prod_normalizedFactors_eq hh_ne, hmon.normalize_eq_self]
      have he_deg : ∑ P : S, e P * P.1.natDegree = n := by
        have h1 : (∏ P : S, P.1 ^ e P).natDegree = ∑ P : S, e P * P.1.natDegree := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun P _ => ((hS_mem P.1).mp P.2).1.pow _)]
          apply Finset.sum_congr rfl
          intro P _
          rw [((hS_mem P.1).mp P.2).1.natDegree_pow]
        rw [← h1, hprod_e, hdeg]
      have he_mem : e ∈ E_n := by
        rw [Finset.mem_filter]
        refine ⟨?_, he_deg⟩
        rw [Fintype.mem_piFinset]
        intro P
        rw [Finset.mem_range]
        have hP_deg1 : 1 ≤ P.1.natDegree := ((hS_mem P.1).mp P.2).2.2.1
        have hle : e P * P.1.natDegree ≤ n := by
          rw [← he_deg]
          exact Finset.single_le_sum (f := fun P : S => e P * P.1.natDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ P)
        have : e P ≤ e P * P.1.natDegree := Nat.le_mul_of_pos_right (e P) hP_deg1
        omega
      exact ⟨e, he_mem, hprod_e⟩
    · -- Value equality: `∏ P : S, χ (aeval α P.1) ^ e P = χ (aeval α (∏ P : S, P.1 ^ e P))`.
      intro e _
      rw [map_prod, hχ_prod]
      apply Finset.prod_congr rfl
      intro P _
      rw [map_pow, hχ_pow]
  -- Step 2: `1 + C (c 1) * X + C (c 2) * X^2` agrees with `geomS` on all `n ≤ m`.
  have hc0 : c 0 = 1 := by
    dsimp only [c]
    have hm0 : monicPolys p 0 = {1} := by
      ext h
      rw [mem_monicPolys_iff, Finset.mem_singleton]
      exact ⟨fun ⟨hmon, hdeg⟩ => Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg,
        fun h1 => h1 ▸ ⟨monic_one, natDegree_one⟩⟩
    rw [hm0, Finset.sum_singleton, map_one, hχ1]
  have hL_eq : ∀ n ≤ m, (1 + C (c 1) * X + C (c 2) * X ^ 2).coeff n = geomS.coeff n := by
    intro n hn
    rw [hgeom_coeff n hn]
    match n with
    | 0 => simp [hc0]
    | 1 => simp [coeff_one]
    | 2 => simp [coeff_one]
    | n' + 3 =>
      dsimp only [c]
      rw [hc_vanish (n' + 3) (by omega)]
      simp [coeff_one]
  -- Step 3: Multiply by `∏ P ∈ S, (1 - C (χ (aeval α P)) * X ^ P.natDegree)` modulo `X^{m+1}`.
  intro n hn
  have hcongr : ∀ {A B P : Polynomial ℂ} {k : ℕ}, (∀ u ≤ k, A.coeff u = B.coeff u) →
      (A * P).coeff k = (B * P).coeff k := by
    intro A B P k h
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ⟨i, j⟩ hij
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    rw [h i (by omega)]
  rw [hcongr (fun u hu => hL_eq u (by omega))]
  dsimp only [geomS]
  rw [← Finset.prod_mul_distrib]
  -- Each factor `geom (χ(P(α))) P.natDegree * (1 - C(χ(P(α))) * X^P.natDegree)` agrees with `1` up to `m`.
  have hfac : ∀ P ∈ S, ∀ u ≤ m,
      (geom (χ (aeval α P)) P.natDegree * (1 - C (χ (aeval α P)) * X ^ P.natDegree)).coeff u =
        (1 : Polynomial ℂ).coeff u := by
    intro P hP u hu
    have hd1 : 1 ≤ P.natDegree := ((hS_mem P).mp hP).2.2.1
    rw [mul_comm]
    dsimp only [geom]
    have htele : ∀ r : ℕ, (1 - C (χ (aeval α P)) * X ^ P.natDegree) *
        (∑ j ∈ Finset.range (r + 1), C (χ (aeval α P) ^ j) * X ^ (j * P.natDegree)) =
        1 - C (χ (aeval α P) ^ (r + 1)) * X ^ ((r + 1) * P.natDegree) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have hc : C (χ (aeval α P) ^ (r + 2)) = C (χ (aeval α P)) * C (χ (aeval α P) ^ (r + 1)) := by
          rw [← map_mul, pow_succ']
        have hx : (X : Polynomial ℂ) ^ ((r + 2) * P.natDegree) =
            X ^ P.natDegree * X ^ ((r + 1) * P.natDegree) := by
          rw [← pow_add]; congr 1; ring
        rw [hc, hx]; ring
    rw [htele m, coeff_sub, coeff_C_mul_X_pow]
    have hne : u ≠ (m + 1) * P.natDegree := by
      have : m + 1 ≤ (m + 1) * P.natDegree := Nat.le_mul_of_pos_right (m + 1) hd1
      omega
    rw [if_neg hne, sub_zero]
  have hprod_one : ∀ (T : Finset (Polynomial (ZMod p))), T ⊆ S →
      ∀ u ≤ m, (∏ P ∈ T, (geom (χ (aeval α P)) P.natDegree *
        (1 - C (χ (aeval α P)) * X ^ P.natDegree))).coeff u = (1 : Polynomial ℂ).coeff u := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => intro u _; simp
    | @insert A T' hA ih =>
      intro u hu
      rw [Finset.prod_insert hA]
      have h1 := hcongr (A := geom (χ (aeval α A)) A.natDegree * (1 - C (χ (aeval α A)) * X ^ A.natDegree))
        (B := 1) (P := ∏ P ∈ T', (geom (χ (aeval α P)) P.natDegree * (1 - C (χ (aeval α P)) * X ^ P.natDegree)))
        (k := u) (fun j hj => hfac A (hT (Finset.mem_insert_self A T')) j (by omega))
      rw [h1, one_mul]
      exact ih (Finset.Subset.trans (Finset.subset_insert A T') hT) u hu
  rw [hprod_one S (Finset.Subset.refl S) n hn, coeff_one]

end MonicAndEuler

end Green84Proof

-- ===== /tmp/v3s4_84_s3b.lean =====
namespace Green84Proof

section SplittingFieldBridge

variable (p : ℕ) [Fact p.Prime]

noncomputable local instance : Fintype (GaloisField p 3) := Fintype.ofFinite _

/-- Repeated Frobenius preserves `aeval` of any polynomial over `ZMod p`. -/
lemma aeval_pow_char_pow {E : Type*} [Field E] [CharP E p] [Algebra (ZMod p) E]
    (P : Polynomial (ZMod p)) (x : E) (t : ℕ) :
    aeval (x ^ (p ^ t)) P = (aeval x P) ^ (p ^ t) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, add_pow_char_pow _ _ p t, hf, hg]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, mul_pow, ← pow_mul, mul_comm (p ^ t) n, pow_mul]
    congr 1
    rw [← map_pow]
    congr 1
    have hcp : ∀ r : ℕ, c ^ (p ^ r) = c := by
      intro r
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
    exact (hcp t).symm

omit [Fact p.Prime] in
/-- Iterated `p^d`-power fixes `x` if `x ^ (p^d) = x`. -/
lemma pow_char_pow_mul_eq {E : Type*} [CommMonoid E] {x : E} {d : ℕ}
    (hx : x ^ (p ^ d) = x) (r : ℕ) :
    x ^ (p ^ (r * d)) = x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, pow_add, pow_mul, ih, hx]

/-- Geometric series identity for `(p ^ (6 * k) - 1) / (p ^ 3 - 1)`. -/
lemma geom_sum_cube (k : ℕ) :
    (p ^ 3 - 1) * (∑ s ∈ Finset.range (2 * k), p ^ (3 * s)) = p ^ (6 * k) - 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
  have hgen : ∀ n : ℕ, (p ^ 3 - 1) * (∑ s ∈ Finset.range n, (p ^ 3) ^ s) = (p ^ 3) ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hle : 1 ≤ (p ^ 3) ^ n := Nat.one_le_pow n (p ^ 3) (by positivity)
      zify [h1, hle, Nat.one_le_pow (n + 1) (p ^ 3) (by positivity)]
      ring
  have hrew : ∑ s ∈ Finset.range (2 * k), p ^ (3 * s) =
      ∑ s ∈ Finset.range (2 * k), (p ^ 3) ^ s := by
    apply Finset.sum_congr rfl
    intro s _; rw [pow_mul]
  rw [hrew, hgen (2 * k), ← pow_mul]
  congr 2; ring

lemma dvd_sub_one_cube (k : ℕ) :
    p ^ 3 - 1 ∣ p ^ (6 * k) - 1 :=
  ⟨∑ s ∈ Finset.range (2 * k), p ^ (3 * s), (geom_sum_cube p k).symm⟩

lemma div_sub_one_cube (k : ℕ) :
    (p ^ (6 * k) - 1) / (p ^ 3 - 1) = ∑ s ∈ Finset.range (2 * k), p ^ (3 * s) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpos : 0 < p ^ 3 - 1 := by
    have : 8 ≤ p ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
    omega
  rw [← geom_sum_cube p k, Nat.mul_div_cancel_left _ hpos]

/-- Bridge from the Euler-Newton prime-power sum over `ZMod p[X]` to the point-count
    sum over the splitting field `E = F_{p^{6k}}`. -/
lemma splitting_field_trace_sum
    (g : (GaloisField p 3)ˣ) (hord : orderOf g = p ^ 3 - 1)
    (χ : GaloisField p 3 → ℂ)
    (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 1) (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b)
    (k : ℕ) (hk : 2 ≤ k) :
    let α : GaloisField p 3 := (g : GaloisField p 3)
    let m := 6 * k
    let Q := p ^ m
    let S := (Finset.Icc 1 m).biUnion (fun d => (monicPolys p d).filter Irreducible)
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : CharP E p)
      (i : GaloisField p 3 →+* E) (f : Polynomial E),
      Fintype.card E = Q ∧
      f.natDegree ≤ 1 + p + p ^ 2 ∧
      f.rootMultiplicity (i α) = 1 ∧
      (∑ γ : (GaloisField p 3)ˣ, (Finset.univ.filter (fun x : E =>
          (f.eval x) ^ ((Q - 1) / (p ^ 3 - 1)) = i γ.1)).card) =
        (Finset.univ.filter (fun x : E => f.eval x ≠ 0)).card ∧
      (∑ P ∈ S.filter (fun P => P.natDegree ∣ m),
          (P.natDegree : ℂ) * (χ (aeval α P)) ^ (m / P.natDegree)) =
        ∑ γ : (GaloisField p 3)ˣ, ((Finset.univ.filter (fun x : E =>
          (f.eval x) ^ ((Q - 1) / (p ^ 3 - 1)) = i γ.1)).card : ℂ) * χ γ.1 := by
  intro α m Q S
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : 0 < p := hp_prime.pos
  have hm_pos : 0 < m := by omega
  have hQ_pos : 0 < Q := pow_pos hp_pos m
  have hK_card : Fintype.card (GaloisField p 3) = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 3 (by norm_num)
  have hK_pow : ∀ c : GaloisField p 3, c ^ (p ^ 3) = c := by
    intro c
    have := FiniteField.pow_card c
    rwa [hK_card] at this
  have hK_pow_mul : ∀ (c : GaloisField p 3) (r : ℕ), c ^ (p ^ (3 * r)) = c := by
    intro c r
    have := pow_char_pow_mul_eq p (hK_pow c) r
    rwa [mul_comm] at this
  -- Build the splitting field `E` of `X ^ Q - X` over `GaloisField p 3`.
  let F_poly : Polynomial (GaloisField p 3) := X ^ Q - X
  let E := F_poly.SplittingField
  let i : GaloisField p 3 →+* E := algebraMap (GaloisField p 3) E
  have hi_inj : Function.Injective i := i.injective
  have : CharP E p := charP_of_injective_algebraMap hi_inj p
  -- `E` is finite over `GaloisField p 3`, hence finite.
  have : Finite E := Module.finite_of_finite (GaloisField p 3)
  let : Fintype E := Fintype.ofFinite E
  -- Step 1: Every element `x : E` satisfies `x ^ Q = x`.
  have hE_pow : ∀ x : E, x ^ Q = x := by
    let R : Subalgebra (GaloisField p 3) E :=
      { carrier := {x : E | x ^ Q = x}
        mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_pow, ha, hb]
        one_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [add_pow_char_pow _ _ p m, ha, hb]
        zero_mem' := by simp [zero_pow hQ_pos.ne']
        algebraMap_mem' := fun c => by
          simp only [Set.mem_ofPred_eq, ← map_pow]
          congr 1
          have hm3 : m = 3 * (2 * k) := by omega
          simpa only [Q, hm3] using hK_pow_mul c (2 * k) }
    have hroot : F_poly.rootSet E ⊆ (R : Set E) := by
      intro r hr
      rw [Polynomial.mem_rootSet] at hr
      have hev : aeval r F_poly = 0 := hr.2
      simp only [F_poly, map_sub, map_pow, aeval_X, sub_eq_zero] at hev
      exact hev
    have htop : (⊤ : Subalgebra (GaloisField p 3) E) ≤ R := by
      rw [← Polynomial.SplittingField.adjoin_rootSet F_poly]
      exact Algebra.adjoin_le hroot
    intro x
    exact htop Algebra.mem_top
  -- Step 2: `Fintype.card E = Q`.
  let F_E : Polynomial E := F_poly.map i
  have hF_E_eq : F_E = X ^ Q - X := by
    simp [F_E, F_poly]
  have hF_E_deg : F_E.natDegree = Q := by
    rw [hF_E_eq]
    have hlt : (X : Polynomial E).degree < ((X : Polynomial E) ^ Q).degree := by
      rw [degree_X, degree_X_pow]
      have hQ2 : 2 ≤ Q := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ p ^ m := Nat.pow_le_pow_left hp2 1 |>.trans (Nat.pow_le_pow_right hp_pos (by omega))
      exact WithBot.coe_lt_coe.mpr (show 1 < Q by omega)
    have : (X ^ Q - X : Polynomial E).degree = (Q : WithBot ℕ) := by
      rw [degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]
    exact natDegree_eq_of_degree_eq_some this
  have hF_E_ne : F_E ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hF_E_deg; omega
  have hF_E_sep : F_E.Separable := by
    rw [Polynomial.Separable]
    have hderiv : F_E.derivative = -1 := by
      rw [hF_E_eq, derivative_sub, derivative_X_pow, derivative_X]
      have hQ0 : (Q : E) = 0 := by
        have hdvd : p ∣ Q := dvd_pow_self p hm_pos.ne'
        exact (CharP.cast_eq_zero_iff E p Q).mpr hdvd
      simp [hQ0]
    rw [hderiv]
    exact ⟨0, -1, by ring⟩
  have hE_card : Fintype.card E = Q := by
    have hsplits : F_E.Splits := Polynomial.SplittingField.splits F_poly
    have hrcard : F_E.roots.card = Q := by
      rw [Polynomial.Splits.natDegree_eq_card_roots hsplits |>.symm, hF_E_deg]
    have hnodup : F_E.roots.Nodup := Polynomial.nodup_roots hF_E_sep
    have htofin : F_E.roots.toFinset = Finset.univ := by
      ext x
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hF_E_ne, IsRoot.def, hF_E_eq]
      simp [hE_pow x]
    calc Fintype.card E = (Finset.univ : Finset E).card := rfl
      _ = F_E.roots.toFinset.card := by rw [htofin]
      _ = F_E.roots.card := Multiset.toFinset_card_of_nodup hnodup
      _ = Q := hrcard
  -- `Module.finrank (ZMod p) E = m`.
  have : Module.Finite (ZMod p) E := Module.Finite.trans (GaloisField p 3) E
  have hE_finrank : Module.finrank (ZMod p) E = m := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := E)
    rw [hE_card, ZMod.card] at h1
    exact Nat.pow_right_injective hp2 h1.symm
  -- Step 3: Define `f` and check its degree and root multiplicity at `i α`.
  let f : Polynomial E :=
    (X - C (i α)) * (X - C (i (α ^ (p ^ 2)))) ^ p * (X - C (i (α ^ p))) ^ (p ^ 2)
  have hf_monic : f.Monic :=
    ((monic_X_sub_C _).mul ((monic_X_sub_C _).pow _)).mul ((monic_X_sub_C _).pow _)
  have hf_deg : f.natDegree ≤ 1 + p + p ^ 2 := by
    have h1 : ((X - C (i α)) * (X - C (i (α ^ (p ^ 2)))) ^ p).Monic :=
      (monic_X_sub_C _).mul ((monic_X_sub_C _).pow _)
    rw [h1.natDegree_mul ((monic_X_sub_C _).pow _),
      (monic_X_sub_C _).natDegree_mul ((monic_X_sub_C _).pow _),
      (monic_X_sub_C _).natDegree_pow, (monic_X_sub_C _).natDegree_pow,
      natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  have hα_ne_p : α ≠ α ^ p := by
    intro heq
    have hg_eq : g ^ (p - 1) = 1 := by
      apply Units.ext
      have h1 : (g : GaloisField p 3) * (g ^ (p - 1) : (GaloisField p 3)ˣ) =
          (g : GaloisField p 3) * 1 := by
        rw [mul_one, Units.val_pow_eq_pow_val, ← pow_succ', Nat.sub_add_cancel hp_pos]
        exact heq.symm
      exact mul_left_cancel₀ g.ne_zero h1
    have hdvd : orderOf g ∣ p - 1 := orderOf_dvd_of_pow_eq_one hg_eq
    have hle : p ^ 3 - 1 ≤ p - 1 := by
      rw [← hord]
      exact Nat.le_of_dvd (by omega) hdvd
    have hgt : p < p ^ 3 := by
      calc p = p ^ 1 := (pow_one p).symm
        _ < p ^ 3 := Nat.pow_lt_pow_right hp_prime.one_lt (by norm_num)
    omega
  have hα_ne_p2 : α ≠ α ^ (p ^ 2) := by
    intro heq
    have hg_eq : g ^ (p ^ 2 - 1) = 1 := by
      apply Units.ext
      have hp2_pos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp_pos
      have h1 : (g : GaloisField p 3) * (g ^ (p ^ 2 - 1) : (GaloisField p 3)ˣ) =
          (g : GaloisField p 3) * 1 := by
        rw [mul_one, Units.val_pow_eq_pow_val, ← pow_succ', Nat.sub_add_cancel hp2_pos]
        exact heq.symm
      exact mul_left_cancel₀ g.ne_zero h1
    have hdvd : orderOf g ∣ p ^ 2 - 1 := orderOf_dvd_of_pow_eq_one hg_eq
    have hp2_sub_pos : 0 < p ^ 2 - 1 := by
      have : 4 ≤ p ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
      omega
    have hle : p ^ 3 - 1 ≤ p ^ 2 - 1 := by
      rw [← hord]
      exact Nat.le_of_dvd hp2_sub_pos hdvd
    have hgt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp_prime.one_lt (by norm_num)
    omega
  have hf_mult : f.rootMultiplicity (i α) = 1 := by
    have hA_ne : ((X - C (i α)) * (X - C (i (α ^ (p ^ 2)))) ^ p) ≠ 0 :=
      ((monic_X_sub_C _).mul ((monic_X_sub_C _).pow _)).ne_zero
    have hC_ne : ((X - C (i (α ^ p))) ^ (p ^ 2)) ≠ 0 := ((monic_X_sub_C _).pow _).ne_zero
    have h1_ne : (X - C (i α)) ≠ 0 := (monic_X_sub_C _).ne_zero
    have h2_ne : ((X - C (i (α ^ (p ^ 2)))) ^ p) ≠ 0 := ((monic_X_sub_C _).pow _).ne_zero
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hA_ne hC_ne),
      Polynomial.rootMultiplicity_mul (mul_ne_zero h1_ne h2_ne)]
    have hr1 : (X - C (i α)).rootMultiplicity (i α) = 1 := Polynomial.rootMultiplicity_X_sub_C_self
    have hr2 : ((X - C (i (α ^ (p ^ 2)))) ^ p).rootMultiplicity (i α) = 0 := by
      apply Polynomial.rootMultiplicity_eq_zero
      simp only [IsRoot.def, eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero p (sub_ne_zero.mpr (fun h => hα_ne_p2 (hi_inj h)))
    have hr3 : ((X - C (i (α ^ p))) ^ (p ^ 2)).rootMultiplicity (i α) = 0 := by
      apply Polynomial.rootMultiplicity_eq_zero
      simp only [IsRoot.def, eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero (p ^ 2) (sub_ne_zero.mpr (fun h => hα_ne_p (hi_inj h)))
    rw [hr1, hr2, hr3]
  -- Step 4: Every `y : E` with `y ^ (p ^ 3 - 1) = 1` is `i γ.1` for a unique `γ : (GaloisField p 3)ˣ`.
  have hK_units_iff : ∀ y : E, (∃ γ : (GaloisField p 3)ˣ, y = i γ.1) ↔ y ^ (p ^ 3 - 1) = 1 := by
    let U : Finset E := Finset.univ.image (fun γ : (GaloisField p 3)ˣ => i γ.1)
    let V : Finset E := Finset.univ.filter (fun y : E => y ^ (p ^ 3 - 1) = 1)
    have hU_sub_V : U ⊆ V := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨γ, _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← map_pow, ← Units.val_pow_eq_pow_val]
      have hcardK : Fintype.card (GaloisField p 3)ˣ = p ^ 3 - 1 := by
        rw [Fintype.card_units, hK_card]
      rw [← hcardK, pow_card_eq_one, Units.val_one, map_one]
    have hU_card : U.card = p ^ 3 - 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => Units.ext (hi_inj h)),
        Finset.card_univ, Fintype.card_units, hK_card]
    have hV_card_le : V.card ≤ p ^ 3 - 1 := by
      let G : Polynomial E := X ^ (p ^ 3 - 1) - 1
      have hG_deg : G.natDegree = p ^ 3 - 1 := by
        have hpos : 0 < p ^ 3 - 1 := by
          have : 8 ≤ p ^ 3 := by
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
          omega
        have hlt : (1 : Polynomial E).degree < ((X : Polynomial E) ^ (p ^ 3 - 1)).degree := by
          rw [degree_one, degree_X_pow]
          exact WithBot.coe_lt_coe.mpr hpos
        have : G.degree = ((p ^ 3 - 1 : ℕ) : WithBot ℕ) := by
          rw [degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]
        exact natDegree_eq_of_degree_eq_some this
      have hG_ne : G ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hG_deg
        have : 8 ≤ p ^ 3 := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
        omega
      have hV_sub : V ⊆ G.roots.toFinset := by
        intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hG_ne, IsRoot.def]
        simp only [G, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
        exact (Finset.mem_filter.mp hy).2
      calc V.card ≤ G.roots.toFinset.card := Finset.card_le_card hV_sub
        _ ≤ G.roots.card := Multiset.toFinset_card_le _
        _ ≤ G.natDegree := Polynomial.card_roots' G
        _ = p ^ 3 - 1 := hG_deg
    have hUV : U = V := Finset.eq_of_subset_of_card_le hU_sub_V (by omega)
    intro y
    have hy : y ∈ U ↔ y ∈ V := by rw [hUV]
    simpa only [U, V, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, eq_comm] using hy
  -- Step 5: Total count of `N γ` equals `#{x : E | f.eval x ≠ 0}`.
  have hN_sum :
      (∑ γ : (GaloisField p 3)ˣ, (Finset.univ.filter (fun x : E =>
          (f.eval x) ^ ((Q - 1) / (p ^ 3 - 1)) = i γ.1)).card) =
        (Finset.univ.filter (fun x : E => f.eval x ≠ 0)).card := by
    let N_exp := (Q - 1) / (p ^ 3 - 1)
    have hmul_exp : N_exp * (p ^ 3 - 1) = Q - 1 := by
      rw [mul_comm]; exact Nat.mul_div_cancel' (dvd_sub_one_cube p k)
    have hmaps : ∀ x ∈ Finset.univ.filter (fun x : E => f.eval x ≠ 0),
        ∃ γ : (GaloisField p 3)ˣ, (f.eval x) ^ N_exp = i γ.1 := by
      intro x hx
      have hne : f.eval x ≠ 0 := (Finset.mem_filter.mp hx).2
      rw [hK_units_iff]
      rw [← pow_mul, hmul_exp]
      have h1 : f.eval x * (f.eval x) ^ (Q - 1) = f.eval x * 1 := by
        rw [mul_one, ← pow_succ', Nat.sub_add_cancel hQ_pos]
        exact hE_pow (f.eval x)
      exact mul_left_cancel₀ hne h1
    -- Partition `Finset.univ.filter (f.eval x ≠ 0)` by the unique `γ : (GaloisField p 3)ˣ`.
    have hbiUnion : (Finset.univ : Finset (GaloisField p 3)ˣ).biUnion
        (fun γ : (GaloisField p 3)ˣ => Finset.univ.filter (fun x : E => (f.eval x) ^ N_exp = i γ.1)) =
        Finset.univ.filter (fun x : E => f.eval x ≠ 0) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨γ, hγ⟩
        intro h0
        rw [h0] at hγ
        have hN_pos : 0 < N_exp := by
          rw [show N_exp = (Q - 1) / (p ^ 3 - 1) from rfl, div_sub_one_cube p k]
          have : 0 < 2 * k := by omega
          calc 0 < p ^ (3 * 0) := by simp
            _ ≤ ∑ s ∈ Finset.range (2 * k), p ^ (3 * s) :=
              Finset.single_le_sum (f := fun s => p ^ (3 * s)) (fun _ _ => Nat.zero_le _)
                (Finset.mem_range.mpr this)
        rw [zero_pow hN_pos.ne'] at hγ
        exact (map_ne_zero_iff i hi_inj).mpr γ.ne_zero hγ.symm
      · intro hne
        exact hmaps x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (GaloisField p 3)ˣ)
        (fun γ : (GaloisField p 3)ˣ => Finset.univ.filter (fun x : E => (f.eval x) ^ N_exp = i γ.1)) := by
      intro γ1 _ γ2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      exact hne (Units.ext (hi_inj (h1.symm.trans h2)))
    rw [← hbiUnion, Finset.card_biUnion hdisj]
  -- Step 6: For each `x : E`, characterize `P = minpoly (ZMod p) x`.
  have hminpoly_props : ∀ x : E,
      let P := minpoly (ZMod p) x
      let d := P.natDegree
      P ∈ S ∧ d ∣ m ∧ x ^ (p ^ d) = x ∧
      (∀ s < d, ∀ t < d, x ^ (p ^ s) = x ^ (p ^ t) → s = t) ∧
      P.map (algebraMap (ZMod p) E) = ∏ t ∈ Finset.range d, (X - C (x ^ (p ^ t))) := by
    intro x P d
    have hint : IsIntegral (ZMod p) x := IsIntegral.of_finite (ZMod p) x
    have hP_mon : P.Monic := minpoly.monic hint
    have hP_irr : Irreducible P := minpoly.irreducible hint
    have hd_pos : 0 < d := minpoly.natDegree_pos hint
    -- `L = (ZMod p)(x)` has dimension `d` over `ZMod p`, so `d ∣ m` and `x ^ (p^d) = x`.
    let L := IntermediateField.adjoin (ZMod p) ({x} : Set E)
    have hL_fin : Module.finrank (ZMod p) L = d :=
      IntermediateField.adjoin.finrank hint
    have hd_dvd : d ∣ m := by
      have hmul := Module.finrank_mul_finrank (ZMod p) L E
      rw [hL_fin, hE_finrank] at hmul
      exact ⟨Module.finrank L E, hmul.symm⟩
    have hd_le : d ≤ m := Nat.le_of_dvd hm_pos hd_dvd
    have hP_S : P ∈ S := by
      simp only [S, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_monicPolys_iff]
      exact ⟨d, ⟨hd_pos, hd_le⟩, ⟨hP_mon, rfl⟩, hP_irr⟩
    have : Finite L := Subtype.finite
    let : Fintype L := Fintype.ofFinite L
    have hL_card : Fintype.card L = p ^ d := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := L)
      rw [ZMod.card, hL_fin] at h1
      exact h1
    have hx_pow_d : x ^ (p ^ d) = x := by
      let xL : L := ⟨x, IntermediateField.subset_adjoin (ZMod p) {x} rfl⟩
      have hxL := FiniteField.pow_card xL
      rw [hL_card] at hxL
      exact congrArg Subtype.val hxL
    -- Injectivity of `t ↦ x ^ (p ^ t)` on `t < d`.
    have hinj : ∀ s < d, ∀ t < d, x ^ (p ^ s) = x ^ (p ^ t) → s = t := by
      have hlt_absurd : ∀ s t, s < t → t < d → x ^ (p ^ s) = x ^ (p ^ t) → False := by
        intro s t hst htd heq
        -- Raise both sides to `p ^ (d - s)` to get `x = x ^ (p ^ (t - s))`.
        have h1 : (x ^ (p ^ s)) ^ (p ^ (d - s)) = (x ^ (p ^ t)) ^ (p ^ (d - s)) :=
          congrArg (fun z => z ^ (p ^ (d - s))) heq
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
          Nat.add_sub_cancel' (le_of_lt (lt_trans hst htd)), hx_pow_d] at h1
        have hadd : t + (d - s) = d + (t - s) := by omega
        rw [hadd, pow_add, pow_mul, hx_pow_d] at h1
        -- So `x` lies in `F_r = {y : E | y ^ (p ^ (t - s)) = y}`, which is a `Subalgebra (ZMod p) E` of card `≤ p^(t - s)`.
        let r := t - s
        have hr_pos : 0 < r := by omega
        have hr_lt : r < d := by omega
        let Fr : IntermediateField (ZMod p) E :=
          { carrier := {y : E | y ^ (p ^ r) = y}
            mul_mem' := fun {a b} ha hb => by
              simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_pow, ha, hb]
            one_mem' := by simp
            add_mem' := fun {a b} ha hb => by
              simp only [Set.mem_ofPred_eq] at ha hb ⊢
              rw [add_pow_char_pow _ _ p r, ha, hb]
            zero_mem' := by simp [zero_pow (pow_pos hp_pos r).ne']
            inv_mem' := fun {a} ha => by
              simp only [Set.mem_ofPred_eq] at ha ⊢
              rw [inv_pow, ha]
            algebraMap_mem' := fun c => by
              simp only [Set.mem_ofPred_eq, ← map_pow]
              congr 1
              have hcp : ∀ u : ℕ, c ^ (p ^ u) = c := by
                intro u
                induction u with
                | zero => simp
                | succ u ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
              exact hcp r }
        have hL_le : L ≤ Fr :=
          IntermediateField.adjoin_le_iff.mpr (by
            intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; exact h1.symm)
        let : Fintype Fr := Fintype.ofFinite Fr
        have hcard_le : Fintype.card L ≤ Fintype.card Fr := by
          have hinj_emb : Function.Injective (fun y : L => (⟨y.1, hL_le y.2⟩ : Fr)) :=
            fun a b h => Subtype.ext (congrArg (Subtype.val : Fr → E) h)
          exact Fintype.card_le_of_injective _ hinj_emb
        have hFr_card_le : Fintype.card Fr ≤ p ^ r := by
          let G : Polynomial E := X ^ (p ^ r) - X
          have hpr_ge2 : 2 ≤ p ^ r := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ p ^ 1 := Nat.pow_le_pow_left hp2 1
              _ ≤ p ^ r := Nat.pow_le_pow_right hp_pos hr_pos
          have hG_deg : G.natDegree = p ^ r := by
            have hlt : (X : Polynomial E).degree < ((X : Polynomial E) ^ (p ^ r)).degree := by
              rw [degree_X, degree_X_pow]
              exact WithBot.coe_lt_coe.mpr (show 1 < p ^ r by omega)
            have : G.degree = ((p ^ r : ℕ) : WithBot ℕ) := by
              rw [degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]
            exact natDegree_eq_of_degree_eq_some this
          have hG_ne : G ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hG_deg; omega
          have hsub : (Finset.univ.image (fun y : Fr => y.1)) ⊆ G.roots.toFinset := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨y', _, rfl⟩
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hG_ne, IsRoot.def]
            simp only [G, eval_sub, eval_pow, eval_X, sub_eq_zero]
            exact y'.2
          calc Fintype.card Fr = (Finset.univ.image (fun y : Fr => y.1)).card := by
                rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
            _ ≤ G.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ G.roots.card := Multiset.toFinset_card_le _
            _ ≤ G.natDegree := Polynomial.card_roots' G
            _ = p ^ r := hG_deg
        rw [hL_card] at hcard_le
        have hpow_lt : p ^ r < p ^ d := Nat.pow_lt_pow_right hp_prime.one_lt hr_lt
        omega
      intro s hs t ht heq
      rcases lt_trichotomy s t with hst | rfl | hts
      · exact absurd heq (fun h => hlt_absurd s t hst ht h)
      · rfl
      · exact absurd heq.symm (fun h => hlt_absurd t s hts hs h)
    -- `P.map (algebraMap (ZMod p) E) = ∏ t ∈ range d, (X - C (x ^ (p ^ t)))`.
    have hP_split : P.map (algebraMap (ZMod p) E) =
        ∏ t ∈ Finset.range d, (X - C (x ^ (p ^ t))) := by
      let PE := P.map (algebraMap (ZMod p) E)
      let Qprod := ∏ t ∈ Finset.range d, (X - C (x ^ (p ^ t)))
      have hdvd : Qprod ∣ PE := by
        apply Finset.prod_dvd_of_coprime
        · intro s hs t ht hne
          have hne_val : x ^ (p ^ s) ≠ x ^ (p ^ t) := fun h =>
            hne (hinj s (Finset.mem_range.mp hs) t (Finset.mem_range.mp ht) h)
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr hne_val))
        · intro t _
          rw [Polynomial.dvd_iff_isRoot, IsRoot.def, Polynomial.eval_map, ← aeval_def,
            aeval_pow_char_pow p P x t, minpoly.aeval (ZMod p) x,
            zero_pow (pow_pos hp_pos t).ne']
      have hQ_mon : Qprod.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
      have hPE_mon : PE.Monic := hP_mon.map _
      have hQ_deg : Qprod.natDegree = d := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
        simp_rw [Polynomial.natDegree_X_sub_C]
        simp
      have hPE_deg : PE.natDegree = d := hP_mon.natDegree_map _
      rcases hdvd with ⟨R, hR⟩
      have hR_ne : R ≠ 0 := by intro h0; rw [h0, mul_zero] at hR; exact hPE_mon.ne_zero hR
      have hR_deg : R.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hR
        rw [hQ_mon.natDegree_mul' hR_ne, hQ_deg, hPE_deg] at this
        omega
      have hR_lc : R.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hR
        rw [Polynomial.leadingCoeff_mul, hQ_mon.leadingCoeff, hPE_mon.leadingCoeff, one_mul] at this
        exact this.symm
      have hR_one : R = 1 := Polynomial.eq_one_of_monic_natDegree_zero hR_lc hR_deg
      change PE = Qprod
      rw [hR, hR_one, mul_one]
    exact ⟨hP_S, hd_dvd, hx_pow_d, hinj, hP_split⟩
  -- Step 7: For each `P ∈ S` with `P.natDegree ∣ m`, the fiber `{x : E | minpoly (ZMod p) x = P}` has card `P.natDegree`.
  have hfiber_card : ∀ P ∈ S, P.natDegree ∣ m →
      (Finset.univ.filter (fun x : E => minpoly (ZMod p) x = P)).card = P.natDegree := by
    intro P hP hd_dvd
    have hP_info : P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ m := by
      simp only [S, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_monicPolys_iff] at hP
      rcases hP with ⟨d, ⟨hd1, hdm⟩, ⟨hmon, rfl⟩, hirr⟩
      exact ⟨hmon, hirr, hd1, hdm⟩
    rcases hP_info with ⟨hP_mon, hP_irr, hd1, _⟩
    -- Find a root `x₀ : E` of `P` by showing `P ∣ X^Q - X` via `AdjoinRoot P`.
    have : Fact (Irreducible P) := ⟨hP_irr⟩
    have : Module.Finite (ZMod p) (AdjoinRoot P) := (AdjoinRoot.powerBasis hP_mon.ne_zero).finite
    have : Finite (AdjoinRoot P) := Module.finite_of_finite (ZMod p)
    let : Fintype (AdjoinRoot P) := Fintype.ofFinite (AdjoinRoot P)
    have hA_fin : Module.finrank (ZMod p) (AdjoinRoot P) = P.natDegree := by
      rw [(AdjoinRoot.powerBasis hP_mon.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    have hA_card : Fintype.card (AdjoinRoot P) = p ^ P.natDegree := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := AdjoinRoot P)
      rw [ZMod.card, hA_fin] at h1
      exact h1
    have hA_pow : ∀ a : AdjoinRoot P, a ^ Q = a := by
      intro a
      rcases hd_dvd with ⟨q, hq⟩
      have ha_d : a ^ (p ^ P.natDegree) = a := by
        have := FiniteField.pow_card a
        rwa [hA_card] at this
      have := pow_char_pow_mul_eq p ha_d q
      rwa [show q * P.natDegree = m by rw [mul_comm]; exact hq.symm] at this
    have hP_dvd_XQ : P ∣ (X ^ Q - X : Polynomial (ZMod p)) := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]
      exact hA_pow (AdjoinRoot.root P)
    have hPE_dvd : P.map (algebraMap (ZMod p) E) ∣ F_E := by
      rcases hP_dvd_XQ with ⟨R, hR⟩
      refine ⟨R.map (algebraMap (ZMod p) E), ?_⟩
      rw [← Polynomial.map_mul, ← hR, hF_E_eq]
      simp
    have hPE_splits : (P.map (algebraMap (ZMod p) E)).Splits :=
      Polynomial.Splits.of_dvd (Polynomial.SplittingField.splits F_poly) hF_E_ne hPE_dvd
    have hPE_roots_card : (P.map (algebraMap (ZMod p) E)).roots.card = P.natDegree := by
      rw [(Polynomial.Splits.natDegree_eq_card_roots hPE_splits).symm, hP_mon.natDegree_map]
    have hPE_ne : P.map (algebraMap (ZMod p) E) ≠ 0 := (hP_mon.map _).ne_zero
    have hroots_nonempty : (P.map (algebraMap (ZMod p) E)).roots ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hPE_roots_card; omega
    rcases Multiset.exists_mem_of_ne_zero hroots_nonempty with ⟨x₀, hx₀⟩
    have hx₀_aeval : aeval x₀ P = 0 := by
      rw [Polynomial.mem_roots hPE_ne, IsRoot.def, Polynomial.eval_map, ← aeval_def] at hx₀
      exact hx₀
    have hx₀_min : minpoly (ZMod p) x₀ = P :=
      (minpoly.eq_of_irreducible_of_monic hP_irr hx₀_aeval hP_mon).symm
    have hprops := hminpoly_props x₀
    rw [hx₀_min] at hprops
    rcases hprops with ⟨_, _, _, hinj, hP_split⟩
    -- Fiber equals `image (fun t => x₀ ^ (p ^ t)) (range P.natDegree)`.
    have hfib_eq : Finset.univ.filter (fun x : E => minpoly (ZMod p) x = P) =
        (Finset.range P.natDegree).image (fun t => x₀ ^ (p ^ t)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hmin
        have haev : aeval x P = 0 := hmin ▸ minpoly.aeval (ZMod p) x
        have hev : (P.map (algebraMap (ZMod p) E)).eval x = 0 := by
          rw [Polynomial.eval_map, ← aeval_def]; exact haev
        rw [hP_split, eval_prod, Finset.prod_eq_zero_iff] at hev
        rcases hev with ⟨t, ht, hzero⟩
        simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hzero
        exact ⟨t, Finset.mem_range.mp ht, hzero.symm⟩
      · rintro ⟨t, _, rfl⟩
        have haev : aeval (x₀ ^ (p ^ t)) P = 0 := by
          rw [aeval_pow_char_pow p P x₀ t, hx₀_aeval, zero_pow (pow_pos hp_pos t).ne']
        exact (minpoly.eq_of_irreducible_of_monic hP_irr haev hP_mon).symm
    rw [hfib_eq, Finset.card_image_of_injOn]
    · exact Finset.card_range P.natDegree
    · intro s hs t ht heq
      exact hinj s (Finset.mem_range.mp hs) t (Finset.mem_range.mp ht) heq
  -- Step 8: Key algebraic identity for every `x : E`:
  --   `i ((aeval α (minpoly (ZMod p) x)) ^ (m / d)) = (f.eval x) ^ ((Q - 1) / (p ^ 3 - 1))`.
  have halg_id : ∀ x : E,
      let P := minpoly (ZMod p) x
      i ((aeval α P) ^ (m / P.natDegree)) = (f.eval x) ^ ((Q - 1) / (p ^ 3 - 1)) := by
    intro x P
    set d := P.natDegree
    have hprops := hminpoly_props x
    rcases hprops with ⟨_, hd_dvd, hx_pow_d, _, hP_split⟩
    have hq_mul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
    have heval_P : i (aeval α P) = ∏ t ∈ Finset.range d, (i α - x ^ (p ^ t)) := by
      have h1 : i (aeval α P) = aeval (i α) P :=
        (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom (ZMod p) (GaloisField p 3) E) α P).symm
      rw [h1, aeval_def, ← Polynomial.eval_map, hP_split, eval_prod]
      apply Finset.prod_congr rfl
      intro t _
      simp
    have hsign : ∏ t ∈ Finset.range d, (i α - x ^ (p ^ t)) =
        (-1 : E) ^ d * ∏ t ∈ Finset.range d, (x ^ (p ^ t) - i α) := by
      have : ∀ t : ℕ, i α - x ^ (p ^ t) = (-1 : E) * (x ^ (p ^ t) - i α) := fun t => by ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hpow_neg1 : ((-1 : E) ^ d) ^ (m / d) = 1 := by
      rw [← pow_mul, hq_mul]
      have hm_even : m = 2 * (3 * k) := by omega
      rw [hm_even, pow_mul]; norm_num
    -- Expand `(∏ t ∈ range d, (x^(p^t) - i α)) ^ (m / d) = ∏ j ∈ range m, (x^(p^j) - i α)`.
    have hprod_m : (∏ t ∈ Finset.range d, (x ^ (p ^ t) - i α)) ^ (m / d) =
        ∏ j ∈ Finset.range m, (x ^ (p ^ j) - i α) := by
      set q := m / d with hq_def
      have hqd : q * d = m := by rw [mul_comm]; exact hq_mul
      have hconst : (∏ t ∈ Finset.range d, (x ^ (p ^ t) - i α)) ^ q =
          ∏ r ∈ Finset.range q, ∏ t ∈ Finset.range d, (x ^ (p ^ (r * d + t)) - i α) := by
        have hcard : q = (Finset.range q).card := (Finset.card_range q).symm
        conv_lhs => rw [hcard]
        rw [← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro r _
        apply Finset.prod_congr rfl
        intro t _
        rw [pow_add, pow_mul, pow_char_pow_mul_eq p hx_pow_d r]
      rw [hconst, ← Finset.prod_product', ← hqd]
      -- Bijection `(range q ×ˢ range d) → range (q * d)` via `(r, t) ↦ r * d + t`.
      have hd_pos : 0 < d := minpoly.natDegree_pos (IsIntegral.of_finite (ZMod p) x)
      refine Finset.prod_bij (fun p' _ => p'.1 * d + p'.2) ?_ ?_ ?_ ?_
      · intro ⟨r, t⟩ hrt
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrt
        rw [Finset.mem_range]
        have h1 : (r + 1) * d ≤ q * d := Nat.mul_le_mul_right d hrt.1
        nlinarith
      · intro ⟨r1, t1⟩ h1 ⟨r2, t2⟩ h2 heq
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1 h2
        dsimp only at heq h1 h2
        have hr : r1 = r2 := by
          have := congrArg (· / d) heq
          rw [mul_comm r1 d, mul_comm r2 d, Nat.mul_add_div hd_pos, Nat.mul_add_div hd_pos,
            Nat.div_eq_of_lt h1.2, Nat.div_eq_of_lt h2.2, add_zero, add_zero] at this
          exact this
        subst hr
        have ht : t1 = t2 := by omega
        subst ht; rfl
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨(j / d, j % d), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt j hd_pos⟩
        · dsimp only
          rw [mul_comm, Nat.div_add_mod]
      · intro _ _; rfl
    -- Now regroup `∏ j ∈ range (6*k), (x^(p^j) - i α)` by `j = 3 * s + u`, `s < 2*k`, `u < 3`.
    have hprod_f : ∏ j ∈ Finset.range m, (x ^ (p ^ j) - i α) =
        ∏ s ∈ Finset.range (2 * k), (f.eval x) ^ (p ^ (3 * s)) := by
      have hm_eq : m = (2 * k) * 3 := by omega
      have hsplit3 : ∏ j ∈ Finset.range m, (x ^ (p ^ j) - i α) =
          ∏ s ∈ Finset.range (2 * k), ∏ u ∈ Finset.range 3, (x ^ (p ^ (3 * s + u)) - i α) := by
        rw [← Finset.prod_product', hm_eq]
        symm
        refine Finset.prod_bij (fun p' _ => 3 * p'.1 + p'.2) ?_ ?_ ?_ ?_
        · intro ⟨s, u⟩ hsu
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hsu
          rw [Finset.mem_range]; omega
        · intro ⟨s1, u1⟩ h1 ⟨s2, u2⟩ h2 heq
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1 h2
          have : s1 = s2 ∧ u1 = u2 := by omega
          exact Prod.ext this.1 this.2
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨(j / 3, j % 3), ?_, ?_⟩
          · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
          · dsimp only; omega
        · intro _ _; rfl
      rw [hsplit3]
      apply Finset.prod_congr rfl
      intro s _
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
      have hf_ev : f.eval x =
          (x - i α) * (x - i (α ^ (p ^ 2))) ^ p * (x - i (α ^ p)) ^ (p ^ 2) := by
        simp [f]
      rw [hf_ev, mul_pow, mul_pow]
      have ht0 : x ^ (p ^ (3 * s + 0)) - i α = (x - i α) ^ (p ^ (3 * s)) := by
        rw [add_zero, sub_pow_char_pow _ _ (3 * s), ← map_pow, hK_pow_mul α s]
      have ht1 : x ^ (p ^ (3 * s + 1)) - i α = ((x - i (α ^ (p ^ 2))) ^ p) ^ (p ^ (3 * s)) := by
        rw [← pow_mul, ← pow_succ', sub_pow_char_pow _ _ (3 * s + 1),
          ← map_pow, ← pow_mul, ← pow_add]
        have hexp : 2 + (3 * s + 1) = 3 * (s + 1) := by omega
        rw [hexp, hK_pow_mul α (s + 1)]
      have ht2 : x ^ (p ^ (3 * s + 2)) - i α = ((x - i (α ^ p)) ^ (p ^ 2)) ^ (p ^ (3 * s)) := by
        rw [← pow_mul, ← pow_add, add_comm 2 (3 * s), sub_pow_char_pow _ _ (3 * s + 2),
          ← map_pow, ← pow_mul, ← pow_succ']
        have hexp : 3 * s + 2 + 1 = 3 * (s + 1) := by omega
        rw [hexp, hK_pow_mul α (s + 1)]
      rw [ht0, ht1, ht2]
    rw [map_pow, heval_P, hsign, mul_pow, hpow_neg1, one_mul, hprod_m, hprod_f,
      Finset.prod_pow_eq_pow_sum, ← div_sub_one_cube p k]
  -- Step 9: Combine everything into the trace sum identity!
  have htrace_eq :
      (∑ P ∈ S.filter (fun P => P.natDegree ∣ m),
          (P.natDegree : ℂ) * (χ (aeval α P)) ^ (m / P.natDegree)) =
        ∑ γ : (GaloisField p 3)ˣ, ((Finset.univ.filter (fun x : E =>
          (f.eval x) ^ ((Q - 1) / (p ^ 3 - 1)) = i γ.1)).card : ℂ) * χ γ.1 := by
    have hχ_pow : ∀ (z : GaloisField p 3) (n : ℕ), χ (z ^ n) = χ z ^ n := by
      intro z n
      induction n with
      | zero => simp [hχ1]
      | succ n ih => rw [pow_succ, pow_succ, hχ_mul, ih]
    -- Rewrite LHS as sum over `x : E` of `χ ((aeval α (minpoly (ZMod p) x)) ^ (m / deg))`.
    have hLHS : (∑ P ∈ S.filter (fun P => P.natDegree ∣ m),
          (P.natDegree : ℂ) * (χ (aeval α P)) ^ (m / P.natDegree)) =
        ∑ x : E, χ ((aeval α (minpoly (ZMod p) x)) ^ (m / (minpoly (ZMod p) x).natDegree)) := by
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : E => minpoly (ZMod p) x)
        (t := S.filter (fun P => P.natDegree ∣ m))]
      · apply Finset.sum_congr rfl
        intro P hP
        rw [Finset.mem_filter] at hP
        have hconst : ∑ x ∈ Finset.univ.filter (fun x : E => minpoly (ZMod p) x = P),
            χ ((aeval α (minpoly (ZMod p) x)) ^ (m / (minpoly (ZMod p) x).natDegree)) =
            ∑ _x ∈ Finset.univ.filter (fun x : E => minpoly (ZMod p) x = P),
              (χ (aeval α P)) ^ (m / P.natDegree) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hmx : minpoly (ZMod p) x = P := (Finset.mem_filter.mp hx).2
          rw [hmx, hχ_pow]
        rw [hconst, Finset.sum_const, nsmul_eq_mul, hfiber_card P hP.1 hP.2]
      · intro x _
        rw [Finset.mem_filter]
        have hpr := hminpoly_props x
        exact ⟨hpr.1, hpr.2.1⟩
    rw [hLHS]
    -- Rewrite RHS by splitting `∑ x : E` into `f.eval x = 0` (gives 0) and `f.eval x ≠ 0` (grouped by `γ`).
    let N_exp := (Q - 1) / (p ^ 3 - 1)
    have hN_pos : 0 < N_exp := by
      rw [show N_exp = (Q - 1) / (p ^ 3 - 1) from rfl, div_sub_one_cube p k]
      calc 0 < p ^ (3 * 0) := by simp
        _ ≤ ∑ s ∈ Finset.range (2 * k), p ^ (3 * s) :=
          Finset.single_le_sum (f := fun s => p ^ (3 * s)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
    have hzero_term : ∀ x : E, f.eval x = 0 →
        χ ((aeval α (minpoly (ZMod p) x)) ^ (m / (minpoly (ZMod p) x).natDegree)) = 0 := by
      intro x hx
      have h1 := halg_id x
      rw [hx, zero_pow hN_pos.ne'] at h1
      have h0 : (aeval α (minpoly (ZMod p) x)) ^ (m / (minpoly (ZMod p) x).natDegree) = 0 :=
        hi_inj (by rw [h1, map_zero])
      rw [h0, hχ0]
    have hsum_nz : ∑ x : E, χ ((aeval α (minpoly (ZMod p) x)) ^ (m / (minpoly (ZMod p) x).natDegree)) =
        ∑ x ∈ Finset.univ.filter (fun x : E => f.eval x ≠ 0),
          χ ((aeval α (minpoly (ZMod p) x)) ^ (m / (minpoly (ZMod p) x).natDegree)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x _ hxnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hxnot
      exact hzero_term x hxnot
    rw [hsum_nz]
    -- Rewrite the filter as the disjoint biUnion over `γ : (GaloisField p 3)ˣ`.
    have hbiUnion : (Finset.univ : Finset (GaloisField p 3)ˣ).biUnion
        (fun γ : (GaloisField p 3)ˣ => Finset.univ.filter (fun x : E => (f.eval x) ^ N_exp = i γ.1)) =
        Finset.univ.filter (fun x : E => f.eval x ≠ 0) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨γ, hγ⟩ h0
        rw [h0, zero_pow hN_pos.ne'] at hγ
        exact (map_ne_zero_iff i hi_inj).mpr γ.ne_zero hγ.symm
      · intro hne
        rw [hK_units_iff]
        have hmul_exp : N_exp * (p ^ 3 - 1) = Q - 1 := by
          rw [mul_comm]; exact Nat.mul_div_cancel' (dvd_sub_one_cube p k)
        rw [← pow_mul, hmul_exp]
        have h1 : f.eval x * (f.eval x) ^ (Q - 1) = f.eval x * 1 := by
          rw [mul_one, ← pow_succ', Nat.sub_add_cancel hQ_pos]
          exact hE_pow (f.eval x)
        exact mul_left_cancel₀ hne h1
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (GaloisField p 3)ˣ)
        (fun γ : (GaloisField p 3)ˣ => Finset.univ.filter (fun x : E => (f.eval x) ^ N_exp = i γ.1)) := by
      intro γ1 _ γ2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne (Units.ext (hi_inj ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)))
    rw [← hbiUnion, Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro γ _
    have hconst : ∑ x ∈ Finset.univ.filter (fun x : E => (f.eval x) ^ N_exp = i γ.1),
        χ ((aeval α (minpoly (ZMod p) x)) ^ (m / (minpoly (ZMod p) x).natDegree)) =
        ∑ _x ∈ Finset.univ.filter (fun x : E => (f.eval x) ^ N_exp = i γ.1), χ γ.1 := by
      apply Finset.sum_congr rfl
      intro x hx
      have h1 := halg_id x
      rw [(Finset.mem_filter.mp hx).2] at h1
      rw [hi_inj h1]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  exact ⟨E, inferInstance, inferInstance, inferInstance, i, f,
    hE_card, hf_deg, hf_mult, hN_sum, htrace_eq⟩

end SplittingFieldBridge

end Green84Proof

-- ===== /tmp/v3s4_84_s4.lean =====
namespace Green84Proof

section AdditiveCharHelpers
open scoped ExponentialSum

lemma additiveChar_zero : e (0 : ℝ) = 1 := by
  simp [additiveChar]

lemma additiveChar_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [additiveChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma additiveChar_int (k : ℤ) : e (k : ℝ) = 1 := by
  simp only [additiveChar]
  have h : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma additiveChar_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  rw [additiveChar_add, additiveChar_int, mul_one]

lemma norm_additiveChar (x : ℝ) : ‖e x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma additiveChar_zmod_add {q : ℕ} [NeZero q] (a b : ZMod q) :
    e (((a + b).val : ℝ) / q) = e ((a.val : ℝ) / q) * e ((b.val : ℝ) / q) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hdiv : ((a.val + b.val : ℕ) : ℝ) =
      (q : ℝ) * (((a.val + b.val) / q : ℕ) : ℝ) + (((a.val + b.val) % q : ℕ) : ℝ) := by
    have := (Nat.div_add_mod (a.val + b.val) q).symm
    exact_mod_cast this
  have hval : (a + b).val = (a.val + b.val) % q := ZMod.val_add a b
  have heq : (a.val : ℝ) / q + (b.val : ℝ) / q =
      ((a + b).val : ℝ) / q + (((a.val + b.val) / q : ℕ) : ℤ) := by
    rw [hval, Int.cast_natCast]
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hdiv' : (a.val : ℝ) + (b.val : ℝ) =
        (q : ℝ) * (((a.val + b.val) / q : ℕ) : ℝ) + (((a.val + b.val) % q : ℕ) : ℝ) := by
      simpa only [Nat.cast_add] using hdiv
    field_simp [hq_ne]
    linarith
  rw [← additiveChar_add, heq, additiveChar_add_int]

lemma additiveChar_ne_one_of_pos_lt_one {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : e x ≠ 1 := by
  intro heq
  simp only [additiveChar] at heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨n, hn⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero (by norm_num)
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Complex.I_ne_zero
  have hmul : (x : ℂ) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    calc (x : ℂ) * (2 * Real.pi * Complex.I)
        = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
  have hxn_c : (x : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi hmul
  have hxn : x = (n : ℝ) := by exact_mod_cast hxn_c
  rw [hxn] at h0 h1
  have hn0 : (0 : ℤ) < n := by exact_mod_cast h0
  have hn1 : n < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- Sum of any nontrivial multiplicative character on a finite field is zero. -/
lemma sum_mul_char_eq_zero {F : Type*} [Field F] [Fintype F]
    (χ : F → ℂ) (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b)
    (hχ_nt : ∃ a : F, a ≠ 0 ∧ χ a ≠ 1) :
    ∑ w : F, χ w = 0 := by
  rcases hχ_nt with ⟨a, ha0, ha1⟩
  have hshift : χ a * ∑ w : F, χ w = ∑ w : F, χ w := by
    rw [Finset.mul_sum]
    have heq : ∑ w : F, χ a * χ w = ∑ w : F, χ (a * w) := by
      apply Finset.sum_congr rfl; intro w _; exact (hχ_mul a w).symm
    rw [heq]
    exact Equiv.sum_comp (Equiv.mulLeft₀ a ha0) χ
  have hzero : (χ a - 1) * ∑ w : F, χ w = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha1)

/-- Sum of any nontrivial additive character on a finite additive group is zero. -/
lemma sum_add_char_eq_zero {G : Type*} [AddCommGroup G] [Fintype G]
    (ψ : G → ℂ) (hψ_add : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (hψ_nt : ∃ a : G, ψ a ≠ 1) :
    ∑ w : G, ψ w = 0 := by
  rcases hψ_nt with ⟨a, ha1⟩
  have hshift : ψ a * ∑ w : G, ψ w = ∑ w : G, ψ w := by
    rw [Finset.mul_sum]
    have heq : ∑ w : G, ψ a * ψ w = ∑ w : G, ψ (a + w) := by
      apply Finset.sum_congr rfl; intro w _; exact (hψ_add a w).symm
    rw [heq]
    exact Equiv.sum_comp (Equiv.addLeft a) ψ
  have hzero : (ψ a - 1) * ∑ w : G, ψ w = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha1)

end AdditiveCharHelpers

section GaloisField3Basis
open scoped ExponentialSum

variable (p : ℕ) [Fact p.Prime]

noncomputable local instance : Fintype (GaloisField p 3) := Fintype.ofFinite _

/-- `{1, α, α^2}` is a `ZMod p`-basis of `GaloisField p 3` whenever `g` generates `(GaloisField p 3)ˣ`. -/
noncomputable def basisEquivGF3 (g : (GaloisField p 3)ˣ) (hord : orderOf g = p ^ 3 - 1) :
    (ZMod p × ZMod p × ZMod p) ≃ GaloisField p 3 := by
  let α : GaloisField p 3 := (g : GaloisField p 3)
  let Φ : (ZMod p × ZMod p × ZMod p) → GaloisField p 3 := fun t =>
    algebraMap (ZMod p) (GaloisField p 3) t.1 * α ^ 2 +
    algebraMap (ZMod p) (GaloisField p 3) t.2.1 * α +
    algebraMap (ZMod p) (GaloisField p 3) t.2.2
  have hΦ_inj : Function.Injective Φ := by
    have hp_prime : p.Prime := Fact.out
    have hp_pos : 0 < p := hp_prime.pos
    intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ heq
    set a := a1 - a2
    set b := b1 - b2
    set c := c1 - c2
    have hzero : aeval α (C a * X ^ 2 + C b * X + C c) = 0 := by
      simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, a, b, c, map_sub]
      have : Φ (a1, b1, c1) - Φ (a2, b2, c2) = 0 := sub_eq_zero.mpr heq
      dsimp only [Φ] at this
      linear_combination this
    by_contra hne
    have habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
      by_contra hall
      push Not at hall
      rcases hall with ⟨ha0, hb0, hc0⟩
      exact hne (by
        have h1 : a1 = a2 := sub_eq_zero.mp ha0
        have h2 : b1 = b2 := sub_eq_zero.mp hb0
        have h3 : c1 = c2 := sub_eq_zero.mp hc0
        rw [h1, h2, h3])
    let h : Polynomial (ZMod p) := C a * X ^ 2 + C b * X + C c
    have hh_ne : h ≠ 0 := by
      intro h0
      have hc2 : h.coeff 2 = a := by simp [h]
      have hc1 : h.coeff 1 = b := by simp [h]
      have hc0' : h.coeff 0 = c := by simp [h]
      rw [h0, coeff_zero] at hc2 hc1 hc0'
      rcases habc with ha | hb | hc
      · exact ha hc2.symm
      · exact hb hc1.symm
      · exact hc hc0'.symm
    have hh_deg : h.natDegree ≤ 2 := by
      refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (natDegree_mul_le) (by simp)
      · exact le_trans (natDegree_mul_le) (by simp)
    have hint : IsIntegral (ZMod p) α := IsIntegral.of_finite (ZMod p) α
    have hdvd : minpoly (ZMod p) α ∣ h := minpoly.dvd (ZMod p) α hzero
    set d := (minpoly (ZMod p) α).natDegree
    have hd_pos : 0 < d := minpoly.natDegree_pos hint
    have hd_le2 : d ≤ 2 := le_trans (Polynomial.natDegree_le_of_dvd hdvd hh_ne) hh_deg
    -- Then `L = (ZMod p)(α)` has card `p ^ d`, so `α ^ (p ^ d) = α`, contradicting `orderOf g = p ^ 3 - 1`.
    let L := IntermediateField.adjoin (ZMod p) ({α} : Set (GaloisField p 3))
    have hL_fin : Module.finrank (ZMod p) L = d := IntermediateField.adjoin.finrank hint
    have : Finite L := Subtype.finite
    let : Fintype L := Fintype.ofFinite L
    have hL_card : Fintype.card L = p ^ d := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := L)
      rw [ZMod.card, hL_fin] at h1
      exact h1
    have hα_pow : α ^ (p ^ d) = α := by
      let αL : L := ⟨α, IntermediateField.subset_adjoin (ZMod p) {α} rfl⟩
      have h1 := FiniteField.pow_card αL
      rw [hL_card] at h1
      exact congrArg Subtype.val h1
    have hpd_ge2 : 2 ≤ p ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ p ^ 1 := Nat.pow_le_pow_left hp_prime.two_le 1
        _ ≤ p ^ d := Nat.pow_le_pow_right hp_pos hd_pos
    have hg_eq : g ^ (p ^ d - 1) = 1 := by
      apply Units.ext
      have h1 : (g : GaloisField p 3) * (g ^ (p ^ d - 1) : (GaloisField p 3)ˣ) =
          (g : GaloisField p 3) * 1 := by
        rw [mul_one, Units.val_pow_eq_pow_val, ← pow_succ', Nat.sub_add_cancel (by omega)]
        exact hα_pow
      exact mul_left_cancel₀ g.ne_zero h1
    have hord_dvd : orderOf g ∣ p ^ d - 1 := orderOf_dvd_of_pow_eq_one hg_eq
    have hord_le : p ^ 3 - 1 ≤ p ^ d - 1 := by
      rw [← hord]; exact Nat.le_of_dvd (by omega) hord_dvd
    have hlt : p ^ d < p ^ 3 := Nat.pow_lt_pow_right hp_prime.one_lt (by omega)
    omega
  have hcard : Fintype.card (ZMod p × ZMod p × ZMod p) = Fintype.card (GaloisField p 3) := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ← Nat.card_eq_fintype_card,
      GaloisField.card p 3 (by norm_num)]
    ring
  exact Equiv.ofBijective Φ ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard⟩)

lemma basisEquivGF3_apply (g : (GaloisField p 3)ˣ) (hord : orderOf g = p ^ 3 - 1)
    (a b c : ZMod p) :
    basisEquivGF3 p g hord (a, b, c) =
      algebraMap (ZMod p) (GaloisField p 3) a * (g : GaloisField p 3) ^ 2 +
      algebraMap (ZMod p) (GaloisField p 3) b * (g : GaloisField p 3) +
      algebraMap (ZMod p) (GaloisField p 3) c := rfl

lemma basisEquivGF3_add (g : (GaloisField p 3)ˣ) (hord : orderOf g = p ^ 3 - 1)
    (t1 t2 : ZMod p × ZMod p × ZMod p) :
    basisEquivGF3 p g hord (t1.1 + t2.1, t1.2.1 + t2.2.1, t1.2.2 + t2.2.2) =
      basisEquivGF3 p g hord t1 + basisEquivGF3 p g hord t2 := by
  rcases t1 with ⟨a1, b1, c1⟩
  rcases t2 with ⟨a2, b2, c2⟩
  simp only [basisEquivGF3_apply, map_add]; ring

lemma basisEquivGF3_smul (g : (GaloisField p 3)ˣ) (hord : orderOf g = p ^ 3 - 1)
    (s : ZMod p) (t : ZMod p × ZMod p × ZMod p) :
    basisEquivGF3 p g hord (s * t.1, s * t.2.1, s * t.2.2) =
      algebraMap (ZMod p) (GaloisField p 3) s * basisEquivGF3 p g hord t := by
  rcases t with ⟨a, b, c⟩
  simp only [basisEquivGF3_apply, map_mul]; ring

/-- The `α^2`-coordinate projection `GaloisField p 3 → ZMod p`. -/
noncomputable def proj2GF3 (g : (GaloisField p 3)ˣ) (hord : orderOf g = p ^ 3 - 1)
    (z : GaloisField p 3) : ZMod p :=
  ((basisEquivGF3 p g hord).symm z).1

lemma proj2GF3_add (g : (GaloisField p 3)ˣ) (hord : orderOf g = p ^ 3 - 1)
    (u v : GaloisField p 3) :
    proj2GF3 p g hord (u + v) = proj2GF3 p g hord u + proj2GF3 p g hord v := by
  let eK := basisEquivGF3 p g hord
  set t1 := eK.symm u
  set t2 := eK.symm v
  have h1 : eK (t1.1 + t2.1, t1.2.1 + t2.2.1, t1.2.2 + t2.2.2) = u + v := by
    rw [basisEquivGF3_add, eK.apply_symm_apply, eK.apply_symm_apply]
  have h2 : eK.symm (u + v) = (t1.1 + t2.1, t1.2.1 + t2.2.1, t1.2.2 + t2.2.2) :=
    eK.symm_apply_eq.mpr h1.symm
  exact congrArg Prod.fst h2

lemma proj2GF3_smul (g : (GaloisField p 3)ˣ) (hord : orderOf g = p ^ 3 - 1)
    (s : ZMod p) (u : GaloisField p 3) :
    proj2GF3 p g hord (algebraMap (ZMod p) (GaloisField p 3) s * u) =
      s * proj2GF3 p g hord u := by
  let eK := basisEquivGF3 p g hord
  set t := eK.symm u
  have h1 : eK (s * t.1, s * t.2.1, s * t.2.2) = algebraMap (ZMod p) (GaloisField p 3) s * u := by
    rw [basisEquivGF3_smul, eK.apply_symm_apply]
  have h2 : eK.symm (algebraMap (ZMod p) (GaloisField p 3) s * u) = (s * t.1, s * t.2.1, s * t.2.2) :=
    eK.symm_apply_eq.mpr h1.symm
  exact congrArg Prod.fst h2

lemma proj2GF3_alpha_sq (g : (GaloisField p 3)ˣ) (hord : orderOf g = p ^ 3 - 1) :
    proj2GF3 p g hord ((g : GaloisField p 3) ^ 2) = 1 := by
  let eK := basisEquivGF3 p g hord
  have h1 : eK (1, 0, 0) = (g : GaloisField p 3) ^ 2 := by
    simp [eK, basisEquivGF3_apply]
  have h2 : eK.symm ((g : GaloisField p 3) ^ 2) = (1, 0, 0) :=
    eK.symm_apply_eq.mpr h1.symm
  exact congrArg Prod.fst h2

lemma proj2GF3_neg (g : (GaloisField p 3)ˣ) (hord : orderOf g = p ^ 3 - 1)
    (u : GaloisField p 3) :
    proj2GF3 p g hord (-u) = -proj2GF3 p g hord u := by
  have h1 : -u = algebraMap (ZMod p) (GaloisField p 3) (-1) * u := by simp
  rw [h1, proj2GF3_smul, neg_one_mul]

/-- The additive character `ψ_K(z) = e(proj2(z).val / p)` on `GaloisField p 3`. -/
noncomputable def psiGF3 (g : (GaloisField p 3)ˣ) (hord : orderOf g = p ^ 3 - 1)
    (z : GaloisField p 3) : ℂ :=
  e (((proj2GF3 p g hord z).val : ℝ) / p)

lemma psiGF3_add (g : (GaloisField p 3)ˣ) (hord : orderOf g = p ^ 3 - 1)
    (u v : GaloisField p 3) :
    psiGF3 p g hord (u + v) = psiGF3 p g hord u * psiGF3 p g hord v := by
  simp only [psiGF3, proj2GF3_add]
  exact additiveChar_zmod_add _ _

lemma psiGF3_nontrivial (g : (GaloisField p 3)ˣ) (hord : orderOf g = p ^ 3 - 1) :
    ∃ z : GaloisField p 3, psiGF3 p g hord z ≠ 1 := by
  refine ⟨(g : GaloisField p 3) ^ 2, ?_⟩
  simp only [psiGF3, proj2GF3_alpha_sq]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have : Fact (1 < p) := ⟨by omega⟩
  have hval : (1 : ZMod p).val = 1 := ZMod.val_one p
  rw [hval, Nat.cast_one]
  apply additiveChar_ne_one_of_pos_lt_one
  · positivity
  · rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < p)

lemma sum_psiGF3_smul (g : (GaloisField p 3)ˣ) (hord : orderOf g = p ^ 3 - 1)
    (u : GaloisField p 3) :
    ∑ t : ZMod p, psiGF3 p g hord (algebraMap (ZMod p) (GaloisField p 3) t * u) =
      if proj2GF3 p g hord u = 0 then (p : ℂ) else 0 := by
  by_cases hu : proj2GF3 p g hord u = 0
  · rw [if_pos hu]
    have hconst : ∀ t : ZMod p,
        psiGF3 p g hord (algebraMap (ZMod p) (GaloisField p 3) t * u) = 1 := by
      intro t
      simp only [psiGF3, proj2GF3_smul, hu, mul_zero, ZMod.val_zero, Nat.cast_zero, zero_div]
      exact additiveChar_zero
    simp [hconst, ZMod.card]
  · rw [if_neg hu]
    let ψ : ZMod p → ℂ := fun t => psiGF3 p g hord (algebraMap (ZMod p) (GaloisField p 3) t * u)
    have hψ_add : ∀ a b : ZMod p, ψ (a + b) = ψ a * ψ b := by
      intro a b
      simp only [ψ, map_add, add_mul, psiGF3_add]
    have hψ_nt : ∃ a : ZMod p, ψ a ≠ 1 := by
      refine ⟨(proj2GF3 p g hord u)⁻¹, ?_⟩
      simp only [ψ, psiGF3, proj2GF3_smul, inv_mul_cancel₀ hu]
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have : Fact (1 < p) := ⟨by omega⟩
      rw [ZMod.val_one p, Nat.cast_one]
      apply additiveChar_ne_one_of_pos_lt_one (by positivity)
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < p)
    exact sum_add_char_eq_zero ψ hψ_add hψ_nt

end GaloisField3Basis

end Green84Proof

-- ===== /tmp/v3s4_84_s4b.lean =====
namespace Green84Proof

section KatzAndUltraflat

variable (p : ℕ) [Fact p.Prime]

noncomputable local instance : Fintype (GaloisField p 3) := Fintype.ofFinite _

/-- Every monic degree-1 polynomial over `ZMod p` has the form `X + C x`. -/
lemma monicPolys_one_eq :
    monicPolys p 1 = Finset.univ.image (fun x : ZMod p => X + C x) := by
  ext h
  rw [mem_monicPolys_iff, Finset.mem_image]
  constructor
  · rintro ⟨hmon, hdeg⟩
    refine ⟨h.coeff 0, Finset.mem_univ _, ?_⟩
    apply Polynomial.ext
    intro k
    match k with
    | 0 => simp
    | 1 =>
      simp only [coeff_add, coeff_X_one, coeff_C_succ, add_zero]
      rw [← hdeg]
      exact hmon.leadingCoeff.symm
    | k' + 2 =>
      simp only [coeff_add, coeff_X, coeff_C]
      rw [if_neg (by omega), if_neg (by omega), add_zero]
      exact (coeff_eq_zero_of_natDegree_lt (show h.natDegree < k' + 2 by omega)).symm
  · rintro ⟨x, _, rfl⟩
    exact ⟨monic_X_add_C x, natDegree_X_add_C x⟩

/-- Every monic degree-2 polynomial over `ZMod p` has the form `X^2 + C b * X + C c`. -/
lemma monicPolys_two_eq :
    monicPolys p 2 = Finset.univ.image (fun bc : ZMod p × ZMod p => X ^ 2 + C bc.1 * X + C bc.2) := by
  ext h
  rw [mem_monicPolys_iff, Finset.mem_image]
  constructor
  · rintro ⟨hmon, hdeg⟩
    refine ⟨(h.coeff 1, h.coeff 0), Finset.mem_univ _, ?_⟩
    apply Polynomial.ext
    intro k
    match k with
    | 0 => simp
    | 1 => simp
    | 2 =>
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
      rw [← hdeg]
      exact hmon.leadingCoeff.symm
    | k' + 3 =>
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        if_neg (by omega : k' + 3 ≠ 2), if_neg (by omega : 1 ≠ k' + 3),
        if_neg (by omega : k' + 3 ≠ 0), mul_zero, add_zero]
      exact (coeff_eq_zero_of_natDegree_lt (show h.natDegree < k' + 3 by omega)).symm
  · rintro ⟨⟨b, c⟩, _, rfl⟩
    have hlt : (C b * X + C c : Polynomial (ZMod p)).degree < ((X : Polynomial (ZMod p)) ^ 2).degree := by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (degree_mul_le _ _) ?_
        have h1 : (C b : Polynomial (ZMod p)).degree ≤ 0 := degree_C_le
        have h2 : (X : Polynomial (ZMod p)).degree ≤ 1 := degree_X_le
        calc (C b).degree + X.degree ≤ (0 : WithBot ℕ) + 1 := add_le_add h1 h2
          _ < ((2 : ℕ) : WithBot ℕ) := by decide
      · exact lt_of_le_of_lt degree_C_le (by decide)
    have hmon : (X ^ 2 + (C b * X + C c)).Monic := (monic_X_pow 2).add_of_left hlt
    have hdeg : (X ^ 2 + (C b * X + C c)).natDegree = 2 := by
      have : (X ^ 2 + (C b * X + C c)).degree = ((2 : ℕ) : WithBot ℕ) := by
        rw [degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
      exact natDegree_eq_of_degree_eq_some this
    simpa only [add_assoc] using And.intro hmon hdeg

/-- For any nontrivial multiplicative character `χ` on `GaloisField p 3` and generator `g`,
    the character sum over monic polynomials of degree `n ≥ 3` vanishes. -/
lemma sum_monicPolys_eq_zero_of_ge_three
    (g : (GaloisField p 3)ˣ) (hord : orderOf g = p ^ 3 - 1)
    (χ : GaloisField p 3 → ℂ) (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b)
    (hχ_nt : ∃ a : GaloisField p 3, a ≠ 0 ∧ χ a ≠ 1)
    (n : ℕ) (hn : 3 ≤ n) :
    ∑ h ∈ monicPolys p n, χ (aeval (g : GaloisField p 3) h) = 0 := by
  let α : GaloisField p 3 := (g : GaloisField p 3)
  let polyOf : (Fin n → ZMod p) → Polynomial (ZMod p) :=
    fun f => X ^ n + ∑ i : Fin n, C (f i) * X ^ i.1
  have hpoly_inj : Function.Injective polyOf := by
    intro f1 f2 heq
    funext i
    have hc := congrArg (fun P => P.coeff i.1) heq
    dsimp only [polyOf] at hc
    rw [coeff_add, coeff_add, coeff_X_pow, if_neg (by omega), zero_add, zero_add,
      finsetSum_coeff, finsetSum_coeff] at hc
    have hsum : ∀ f : Fin n → ZMod p,
        ∑ j : Fin n, (C (f j) * X ^ j.1).coeff i.1 = f i := by
      intro f
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [coeff_C_mul_X_pow, if_neg (fun h => hji (Fin.ext h.symm))]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rwa [hsum f1, hsum f2] at hc
  change ∑ h ∈ Finset.univ.image polyOf, χ (aeval α h) = 0
  rw [Finset.sum_image (fun a _ b _ h => hpoly_inj h)]
  -- Split `Fin n → ZMod p` into high coefficients `Fin (n - 3) → ZMod p` and low triple `ZMod p × ZMod p × ZMod p`.
  let eFin : ((Fin (n - 3) → ZMod p) × (ZMod p × ZMod p × ZMod p)) ≃ (Fin n → ZMod p) :=
    { toFun := fun ⟨hi, a, b, c⟩ i =>
        if h0 : i.1 = 0 then c
        else if h1 : i.1 = 1 then b
        else if h2 : i.1 = 2 then a
        else hi ⟨i.1 - 3, by omega⟩
      invFun := fun f =>
        (fun j => f ⟨j.1 + 3, by omega⟩, (f ⟨2, by omega⟩, f ⟨1, by omega⟩, f ⟨0, by omega⟩))
      left_inv := fun ⟨hi, a, b, c⟩ => by
        ext
        · simp
        · simp
        · simp
        · simp
      right_inv := fun f => by
        funext ⟨i, hi_lt⟩
        by_cases h0 : i = 0
        · subst h0; simp
        · by_cases h1 : i = 1
          · subst h1; simp
          · by_cases h2 : i = 2
            · subst h2; simp
            · simp only [h0, h1, h2, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega }
  rw [← Equiv.sum_comp eFin, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro hi _
  let z0 : GaloisField p 3 :=
    α ^ n + ∑ j : Fin (n - 3), algebraMap (ZMod p) (GaloisField p 3) (hi j) * α ^ (j.1 + 3)
  have haeval_eq : ∀ t : ZMod p × ZMod p × ZMod p,
      aeval α (polyOf (eFin (hi, t))) = z0 + basisEquivGF3 p g hord t := by
    intro ⟨a, b, c⟩
    dsimp only [polyOf, z0]
    rw [map_add, map_pow, aeval_X, map_sum]
    have hsplit : ∑ i : Fin n, (aeval α) (C (eFin (hi, a, b, c) i) * X ^ i.1) =
        (∑ j : Fin (n - 3), algebraMap (ZMod p) (GaloisField p 3) (hi j) * α ^ (j.1 + 3)) +
        basisEquivGF3 p g hord (a, b, c) := by
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let i2 : Fin n := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
      have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp only [i0, i2] at this; omega
      have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp only [i1, i2] at this; omega
      let low : Finset (Fin n) := {i0, i1, i2}
      have hcompl : ∑ i : Fin n, (aeval α) (C (eFin (hi, a, b, c) i) * X ^ i.1) =
          (∑ i ∈ Finset.univ \ low, (aeval α) (C (eFin (hi, a, b, c) i) * X ^ i.1)) +
          ∑ i ∈ low, (aeval α) (C (eFin (hi, a, b, c) i) * X ^ i.1) := by
        rw [Finset.sum_sdiff (Finset.subset_univ low)]
      rw [hcompl]
      congr 1
      · have hge3 : ∀ x ∈ Finset.univ \ low, 3 ≤ x.1 := by
          intro x hx
          have hx' : x ≠ i0 ∧ x ≠ i1 ∧ x ≠ i2 := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, low, Finset.mem_insert,
              Finset.mem_singleton, not_or] at hx
            exact hx
          by_contra hlt
          have : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by omega
          rcases this with h | h | h
          · exact hx'.1 (Fin.ext h)
          · exact hx'.2.1 (Fin.ext h)
          · exact hx'.2.2 (Fin.ext h)
        refine Finset.sum_bij (fun i hi_mem => (⟨i.1 - 3, by have := hge3 i hi_mem; have := i.2; omega⟩ : Fin (n - 3))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x hx y hy hxy
          have hxv := hge3 x hx
          have hyv := hge3 y hy
          have hval := congrArg Fin.val hxy
          dsimp only at hval
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨j.1 + 3, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, low, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only [i0, i1, i2] at this; omega)
          · apply Fin.ext; dsimp only; omega
        · intro x hx
          have hxv := hge3 x hx
          simp only [map_mul, aeval_C, map_pow, aeval_X, eFin, Equiv.coe_fn_mk]
          have h0 : x.1 ≠ 0 := by omega
          have h1 : x.1 ≠ 1 := by omega
          have h2 : x.1 ≠ 2 := by omega
          simp only [h0, h1, h2, ↓reduceDIte]
          congr 2; omega
      · have hi0_not : i0 ∉ ({i1, i2} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h01, h02⟩
        have hi1_not : i1 ∉ ({i2} : Finset (Fin n)) := by
          simp only [Finset.mem_singleton]
          exact h12
        have he0 : eFin (hi, a, b, c) i0 = c := by simp [eFin, i0]
        have he1 : eFin (hi, a, b, c) i1 = b := by simp [eFin, i1]
        have he2 : eFin (hi, a, b, c) i2 = a := by simp [eFin, i2]
        rw [show low = insert i0 (insert i1 {i2}) from rfl,
          Finset.sum_insert hi0_not, Finset.sum_insert hi1_not, Finset.sum_singleton,
          he0, he1, he2]
        simp only [i0, i1, i2, map_mul, aeval_C, map_pow, aeval_X, pow_zero, mul_one, pow_one,
          basisEquivGF3_apply, α]
        ring
    rw [hsplit]
    ring
  simp_rw [haeval_eq]
  rw [Equiv.sum_comp (basisEquivGF3 p g hord) (fun z => χ (z0 + z))]
  have hshift_eq : ∑ i : GaloisField p 3, χ (z0 + i) =
      ∑ i : GaloisField p 3, χ (Equiv.addLeft z0 i) := rfl
  rw [hshift_eq, Equiv.sum_comp (Equiv.addLeft z0) χ]
  exact sum_mul_char_eq_zero χ hχ_mul hχ_nt

/-- **Katz's character sum bound** for `GaloisField p 3`:
    for any prime `p`, multiplicative generator `g` of `(GaloisField p 3)ˣ`, and nontrivial
    multiplicative character `χ : GaloisField p 3 → ℂ`,
    `‖∑ x : ZMod p, χ (x + g)‖ ≤ 2 * √p`. -/
lemma katz_char_sum_bound
    (g : (GaloisField p 3)ˣ) (hord : orderOf g = p ^ 3 - 1)
    (χ : GaloisField p 3 → ℂ)
    (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 1)
    (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b)
    (hχ_norm : ∀ z : GaloisField p 3, z ≠ 0 → ‖χ z‖ = 1)
    (hχ_nt : ∃ a : GaloisField p 3, a ≠ 0 ∧ χ a ≠ 1) :
    ‖∑ x : ZMod p, χ (algebraMap (ZMod p) (GaloisField p 3) x + (g : GaloisField p 3))‖ ≤
      2 * Real.sqrt (p : ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : 0 < p := hp_prime.pos
  have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hK_card : Fintype.card (GaloisField p 3) = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 3 (by norm_num)
  let α : GaloisField p 3 := (g : GaloisField p 3)
  let c (n : ℕ) : ℂ := ∑ h ∈ monicPolys p n, χ (aeval α h)
  -- Express `c 1` and `c 2` explicitly.
  have hc1_eq : c 1 = ∑ x : ZMod p, χ (algebraMap (ZMod p) (GaloisField p 3) x + α) := by
    dsimp only [c]
    rw [monicPolys_one_eq p, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro x _
      simp [add_comm]
    · intro x _ y _ heq
      have := congrArg (fun P => P.coeff 0) heq
      simpa using this
  rw [← hc1_eq]
  have hc2_eq : c 2 = ∑ b : ZMod p, ∑ c' : ZMod p, χ (basisEquivGF3 p g hord (1, b, c')) := by
    dsimp only [c]
    rw [monicPolys_two_eq p, Finset.sum_image]
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c' _
      simp [basisEquivGF3_apply, α]
    · intro ⟨b1, c1⟩ _ ⟨b2, c2⟩ _ heq
      have h1 := congrArg (fun P => P.coeff 1) heq
      have h0 := congrArg (fun P => P.coeff 0) heq
      simp at h1 h0
      exact Prod.ext h1 h0
  have hc2_filter : c 2 = ∑ z ∈ Finset.univ.filter (fun z => proj2GF3 p g hord z = 1), χ z := by
    rw [hc2_eq]
    have hbij : Finset.univ.filter (fun z => proj2GF3 p g hord z = 1) =
        Finset.univ.image (fun bc : ZMod p × ZMod p => basisEquivGF3 p g hord (1, bc.1, bc.2)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hproj
        let eK := basisEquivGF3 p g hord
        refine ⟨((eK.symm z).2.1, (eK.symm z).2.2), ?_⟩
        have h1 : (1, (eK.symm z).2.1, (eK.symm z).2.2) = eK.symm z := by
          ext
          · exact hproj.symm
          · rfl
          · rfl
        rw [h1, eK.apply_symm_apply]
      · rintro ⟨⟨b, c'⟩, rfl⟩
        change ((basisEquivGF3 p g hord).symm (basisEquivGF3 p g hord (1, b, c'))).1 = 1
        rw [Equiv.symm_apply_apply]
    rw [hbij, Finset.sum_image]
    · rw [Fintype.sum_prod_type]
    · intro ⟨b1, c1⟩ _ ⟨b2, c2⟩ _ heq
      have h := (basisEquivGF3 p g hord).injective heq
      exact Prod.ext (congrArg (fun t => t.2.1) h) (congrArg (fun t => t.2.2) h)
  -- Express `(p : ℂ) * c 2` as product of two Gauss sums!
  let ψK := psiGF3 p g hord
  let GK : ℂ := ∑ z : GaloisField p 3, χ z * ψK z
  have hGK_sq : ‖GK‖ ^ 2 = (p : ℝ) ^ 3 := by
    have h1 := gauss_sum_norm_sq χ hχ0 hχ_mul hχ_norm hχ_nt ψK
      (psiGF3_add p g hord) (fun z => norm_additiveChar _) (psiGF3_nontrivial p g hord)
    rw [hK_card, Nat.cast_pow] at h1
    exact h1
  let χ_sub : ZMod p → ℂ := fun t => star (χ (algebraMap (ZMod p) (GaloisField p 3) t))
  let ψ_sub : ZMod p → ℂ := fun t => ψK (-(algebraMap (ZMod p) (GaloisField p 3) t * α ^ 2))
  let Gsub : ℂ := ∑ t : ZMod p, χ_sub t * ψ_sub t
  have hχ_inv : ∀ z : GaloisField p 3, z ≠ 0 → χ z⁻¹ = star (χ z) := by
    intro z hz
    have h1 : χ z * χ z⁻¹ = 1 := by rw [← hχ_mul, mul_inv_cancel₀ hz, hχ1]
    have h2 : χ z * star (χ z) = 1 := by
      have hmc := Complex.mul_conj (χ z)
      rw [Complex.normSq_eq_norm_sq, hχ_norm z hz] at hmc
      simpa using hmc
    have hne : χ z ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    exact mul_left_cancel₀ hne (h1.trans h2.symm)
  have hproj_α2 : proj2GF3 p g hord (α ^ 2) = 1 := proj2GF3_alpha_sq p g hord
  have hpc2_eq : (p : ℂ) * c 2 = GK * Gsub := by
    have hstep1 : (p : ℂ) * c 2 = ∑ z : GaloisField p 3,
        χ z * (if proj2GF3 p g hord (z - α ^ 2) = 0 then (p : ℂ) else 0) := by
      rw [hc2_filter, Finset.mul_sum]
      have hfilt_eq : Finset.univ.filter (fun z => proj2GF3 p g hord z = 1) =
          Finset.univ.filter (fun z => proj2GF3 p g hord (z - α ^ 2) = 0) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_add_neg,
          proj2GF3_add, proj2GF3_neg, hproj_α2]
        exact ⟨fun h => by rw [h, add_neg_cancel], fun h => eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)⟩
      rw [hfilt_eq]
      symm
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      apply Finset.sum_congr rfl; intro z _; ring
    rw [hstep1]
    have hstep2 : ∑ z : GaloisField p 3,
        χ z * (if proj2GF3 p g hord (z - α ^ 2) = 0 then (p : ℂ) else 0) =
        ∑ z : GaloisField p 3,
          χ z * ∑ t : ZMod p, ψK (algebraMap (ZMod p) (GaloisField p 3) t * (z - α ^ 2)) := by
      apply Finset.sum_congr rfl; intro z _
      rw [sum_psiGF3_smul p g hord (z - α ^ 2)]
    rw [hstep2]
    have hstep3 : ∑ z : GaloisField p 3,
        χ z * ∑ t : ZMod p, ψK (algebraMap (ZMod p) (GaloisField p 3) t * (z - α ^ 2)) =
        ∑ t : ZMod p, ψ_sub t * ∑ z : GaloisField p 3,
          χ z * ψK (algebraMap (ZMod p) (GaloisField p 3) t * z) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro z _
      have hmul_sub : algebraMap (ZMod p) (GaloisField p 3) t * (z - α ^ 2) =
          algebraMap (ZMod p) (GaloisField p 3) t * z + -(algebraMap (ZMod p) (GaloisField p 3) t * α ^ 2) := by
        ring
      rw [hmul_sub]
      dsimp only [ψ_sub, ψK]
      rw [psiGF3_add]
      ring
    rw [hstep3]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t = 0
    · subst ht
      have h0 : ∑ z : GaloisField p 3, χ z * ψK (algebraMap (ZMod p) (GaloisField p 3) 0 * z) = 0 := by
        have hψ0 : ψK 0 = 1 := by
          have h := psiGF3_add p g hord 0 0
          rw [add_zero] at h
          have hne : ψK 0 ≠ 0 := by
            intro h0'; have := norm_additiveChar (((proj2GF3 p g hord 0).val : ℝ) / p)
            change ‖ψK 0‖ = 1 at this
            rw [h0', norm_zero] at this; norm_num at this
          exact mul_left_cancel₀ hne (by rw [← h, mul_one])
        simp only [map_zero, zero_mul, hψ0, mul_one]
        exact sum_mul_char_eq_zero χ hχ_mul hχ_nt
      rw [h0, mul_zero]
      simp [χ_sub, hχ0]
    · set tK := algebraMap (ZMod p) (GaloisField p 3) t
      have htK : tK ≠ 0 := (map_ne_zero_iff _ (algebraMap (ZMod p) (GaloisField p 3)).injective).mpr ht
      have hchg : ∑ z : GaloisField p 3, χ z * ψK (tK * z) = χ tK⁻¹ * GK := by
        rw [← Equiv.sum_comp (Equiv.mulLeft₀ tK⁻¹ (inv_ne_zero htK))]
        dsimp only [GK]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        simp only [Equiv.mulLeft₀_apply, hχ_mul, mul_inv_cancel_left₀ htK]
        ring
      rw [hchg, hχ_inv tK htK]
      dsimp only [χ_sub, tK]
      ring
  have hψsub_add : ∀ a b : ZMod p, ψ_sub (a + b) = ψ_sub a * ψ_sub b := by
    intro a b
    dsimp only [ψ_sub, ψK]
    have : -(algebraMap (ZMod p) (GaloisField p 3) (a + b) * α ^ 2) =
        -(algebraMap (ZMod p) (GaloisField p 3) a * α ^ 2) +
        -(algebraMap (ZMod p) (GaloisField p 3) b * α ^ 2) := by rw [map_add]; ring
    rw [this, psiGF3_add]
  have hψsub_nt : ∃ a : ZMod p, ψ_sub a ≠ 1 := by
    refine ⟨-1, ?_⟩
    dsimp only [ψ_sub, ψK]
    simp only [map_neg, map_one, neg_mul, one_mul, neg_neg, psiGF3, hproj_α2]
    have : Fact (1 < p) := ⟨by omega⟩
    rw [ZMod.val_one p, Nat.cast_one]
    apply additiveChar_ne_one_of_pos_lt_one (by positivity)
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < p)
  have hψsub_zero : ψ_sub 0 = 1 := by
    have h := hψsub_add 0 0
    rw [add_zero] at h
    have hne : ψ_sub 0 ≠ 0 := by
      intro h0'; have : ‖ψ_sub 0‖ = 1 := norm_additiveChar _
      rw [h0', norm_zero] at this; norm_num at this
    exact mul_left_cancel₀ hne (by rw [← h, mul_one])
  -- Split into Case 1 (`χ` trivial on `ZMod p`) and Case 2 (`χ` nontrivial on `ZMod p`).
  by_cases htriv : ∀ t : ZMod p, t ≠ 0 → χ (algebraMap (ZMod p) (GaloisField p 3) t) = 1
  · -- Case 1: `1 + c 1 + c 2 = 0` and `‖c 2‖ = √p`, hence `‖c 1‖ ≤ 1 + √p ≤ 2 √p`.
    have hGsub : Gsub = -1 := by
      dsimp only [Gsub]
      have h0 := sum_add_char_eq_zero ψ_sub hψsub_add hψsub_nt
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at h0 ⊢
      have hterm0 : χ_sub 0 * ψ_sub 0 = 0 := by simp [χ_sub, hχ0]
      have herase : ∑ t ∈ Finset.univ.erase (0 : ZMod p), χ_sub t * ψ_sub t =
          ∑ t ∈ Finset.univ.erase (0 : ZMod p), ψ_sub t := by
        apply Finset.sum_congr rfl
        intro t ht
        have hne : t ≠ 0 := Finset.ne_of_mem_erase ht
        simp [χ_sub, htriv t hne]
      rw [hterm0, zero_add, herase]
      rw [hψsub_zero] at h0
      linear_combination h0
    have hc2_norm : ‖c 2‖ = Real.sqrt (p : ℝ) := by
      have h1 : ‖(p : ℂ) * c 2‖ ^ 2 = (p : ℝ) ^ 3 := by
        rw [hpc2_eq, norm_mul, mul_pow, hGK_sq, hGsub, norm_neg, norm_one, one_pow, mul_one]
      rw [norm_mul, Complex.norm_natCast, mul_pow] at h1
      have hsq : ‖c 2‖ ^ 2 = (p : ℝ) :=
        mul_left_cancel₀ (pow_ne_zero 2 hp_rpos.ne') (by linear_combination h1)
      rw [← Real.sqrt_sq (norm_nonneg (c 2)), hsq]
    -- Show `((p - 1 : ℕ) : ℂ) * (1 + c 1 + c 2) = ∑ z, χ z = 0`.
    have hsum_all : ((p - 1 : ℕ) : ℂ) * (1 + c 1 + c 2) = 0 := by
      have hzero : ∑ z : GaloisField p 3, χ z = 0 := sum_mul_char_eq_zero χ hχ_mul hχ_nt
      rw [← Equiv.sum_comp (basisEquivGF3 p g hord), Fintype.sum_prod_type] at hzero
      simp_rw [Fintype.sum_prod_type] at hzero
      -- Split outer sum over `a : ZMod p` into `a = 0` and `a ≠ 0`.
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hzero
      have ha_nz : ∑ a ∈ Finset.univ.erase (0 : ZMod p),
          ∑ b : ZMod p, ∑ c' : ZMod p, χ (basisEquivGF3 p g hord (a, b, c')) =
          ((p - 1 : ℕ) : ℂ) * c 2 := by
        have hconst : ∀ a ∈ Finset.univ.erase (0 : ZMod p),
            ∑ b : ZMod p, ∑ c' : ZMod p, χ (basisEquivGF3 p g hord (a, b, c')) = c 2 := by
          intro a ha
          have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
          rw [hc2_eq]
          rw [← Equiv.sum_comp (Equiv.mulLeft₀ a ha0)]
          apply Finset.sum_congr rfl; intro b _
          rw [← Equiv.sum_comp (Equiv.mulLeft₀ a ha0)]
          apply Finset.sum_congr rfl; intro c' _
          simp only [Equiv.mulLeft₀_apply]
          have hsm : basisEquivGF3 p g hord (a, a * b, a * c') =
              algebraMap (ZMod p) (GaloisField p 3) a * basisEquivGF3 p g hord (1, b, c') := by
            simpa only [mul_one] using basisEquivGF3_smul p g hord a (1, b, c')
          rw [hsm, hχ_mul, htriv a ha0, one_mul]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      -- Split `a = 0` term into `b = 0` and `b ≠ 0`.
      have ha_z : ∑ b : ZMod p, ∑ c' : ZMod p, χ (basisEquivGF3 p g hord (0, b, c')) =
          ((p - 1 : ℕ) : ℂ) * 1 + ((p - 1 : ℕ) : ℂ) * c 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
        congr 1
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
          have h00 : χ (basisEquivGF3 p g hord (0, 0, 0)) = 0 := by
            simp [basisEquivGF3_apply, hχ0]
          have hc_nz : ∑ c' ∈ Finset.univ.erase (0 : ZMod p),
              χ (basisEquivGF3 p g hord (0, 0, c')) = ((p - 1 : ℕ) : ℂ) * 1 := by
            have hconst : ∀ c' ∈ Finset.univ.erase (0 : ZMod p),
                χ (basisEquivGF3 p g hord (0, 0, c')) = 1 := by
              intro c' hc'
              simp only [basisEquivGF3_apply, map_zero, zero_mul, zero_add]
              exact htriv c' (Finset.ne_of_mem_erase hc')
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
          rw [h00, zero_add, hc_nz]
        · have hconst : ∀ b ∈ Finset.univ.erase (0 : ZMod p),
              ∑ c' : ZMod p, χ (basisEquivGF3 p g hord (0, b, c')) = c 1 := by
            intro b hb
            have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
            rw [hc1_eq]
            rw [← Equiv.sum_comp (Equiv.mulLeft₀ b hb0)]
            apply Finset.sum_congr rfl; intro c' _
            simp only [Equiv.mulLeft₀_apply]
            have hsm : basisEquivGF3 p g hord (0, b, b * c') =
                algebraMap (ZMod p) (GaloisField p 3) b *
                  (algebraMap (ZMod p) (GaloisField p 3) c' + α) := by
              simp only [basisEquivGF3_apply, map_zero, zero_mul, zero_add, map_mul, α]; ring
            rw [hsm, hχ_mul, htriv b hb0, one_mul]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      rw [ha_z, ha_nz] at hzero
      linear_combination hzero
    have hp1_ne : ((p - 1 : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (by omega : p - 1 ≠ 0)
    have h12 : 1 + c 1 + c 2 = 0 := (mul_eq_zero.mp hsum_all).resolve_left hp1_ne
    have hc1_eq' : c 1 = -(1 + c 2) := by linear_combination h12
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ p))
    calc ‖c 1‖ = ‖1 + c 2‖ := by rw [hc1_eq', norm_neg]
      _ ≤ ‖(1 : ℂ)‖ + ‖c 2‖ := norm_add_le _ _
      _ = 1 + Real.sqrt (p : ℝ) := by rw [norm_one, hc2_norm]
      _ ≤ 2 * Real.sqrt (p : ℝ) := by linarith
  · -- Case 2: `χ` is nontrivial on `ZMod p`, so `‖c 2‖ = p` and Stepanov + Weil applies!
    push Not at htriv
    rcases htriv with ⟨t₀, ht₀0, ht₀1⟩
    have hχsub_nt : ∃ t : ZMod p, t ≠ 0 ∧ χ_sub t ≠ 1 := by
      refine ⟨t₀, ht₀0, ?_⟩
      intro heq
      apply ht₀1
      have := congrArg star heq
      simpa [χ_sub] using this
    have hGsub_sq : ‖Gsub‖ ^ 2 = (p : ℝ) := by
      have h1 := gauss_sum_norm_sq χ_sub
        (by simp [χ_sub, hχ0])
        (fun a b => by simp [χ_sub, map_mul, hχ_mul])
        (fun a ha => by
          dsimp only [χ_sub]
          rw [norm_star]
          exact hχ_norm _ ((map_ne_zero_iff _ (algebraMap (ZMod p) (GaloisField p 3)).injective).mpr ha))
        hχsub_nt ψ_sub hψsub_add (fun _ => norm_additiveChar _) hψsub_nt
      rw [ZMod.card] at h1
      exact h1
    have hc2_norm : ‖c 2‖ = (p : ℝ) := by
      have h1 : ‖(p : ℂ) * c 2‖ ^ 2 = (p : ℝ) ^ 4 := by
        rw [hpc2_eq, norm_mul, mul_pow, hGK_sq, hGsub_sq]; ring
      rw [norm_mul, Complex.norm_natCast, mul_pow] at h1
      have hsq : ‖c 2‖ ^ 2 = (p : ℝ) ^ 2 :=
        mul_left_cancel₀ (pow_ne_zero 2 hp_rpos.ne') (by linear_combination h1)
      have hnonneg : 0 ≤ ‖c 2‖ := norm_nonneg _
      nlinarith
    -- Factor `1 + C (c 1) * X + C (c 2) * X ^ 2 = (1 - C ω₁ * X) * (1 - C ω₂ * X)`.
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq ((c 1) ^ 2 - 4 * c 2) (by norm_num : 0 < 2)
    let ω₁ : ℂ := (-c 1 + δ) / 2
    let ω₂ : ℂ := (-c 1 - δ) / 2
    have hω_sum : ω₁ + ω₂ = -c 1 := by dsimp only [ω₁, ω₂]; ring
    have hω_prod : ω₁ * ω₂ = c 2 := by
      dsimp only [ω₁, ω₂]
      linear_combination -hδ / 4
    have hω_norm_prod : ‖ω₁ * ω₂‖ = (p : ℝ) := by rw [hω_prod, hc2_norm]
    have hpoly_fac : (1 - C ω₁ * X) * (1 - C ω₂ * X) = 1 + C (c 1) * X + C (c 2) * X ^ 2 := by
      have h1 : (1 - C ω₁ * X) * (1 - C ω₂ * X) =
          1 - C (ω₁ + ω₂) * X + C (ω₁ * ω₂) * X ^ 2 := by
        simp only [map_add, map_mul]; ring
      rw [h1, hω_sum, hω_prod, map_neg]; ring
    -- Apply `power_sum_to_weil_bound` with `K₀ = 2` and explicit `C₀`.
    let D : ℕ := p ^ 3 - 1
    let M : ℕ := 1 + p + p ^ 2
    let C₀ : ℝ := (2 * (D : ℝ) * (2 * (M : ℝ) + 2) + (M : ℝ))
    have hpow_bound : ∀ k : ℕ, 2 ≤ k → ‖ω₁ ^ (6 * k) + ω₂ ^ (6 * k)‖ ≤ C₀ * ((p : ℝ) ^ (3 * k)) := by
      intro k hk
      set m := 6 * k
      set Q := p ^ m
      set K_sq := p ^ (3 * k)
      let S := (Finset.Icc 1 m).biUnion (fun d => (monicPolys p d).filter Irreducible)
      have hKsq_sq : K_sq ^ 2 = Q := by dsimp only [K_sq, Q, m]; rw [← pow_mul]; congr 1; omega
      have hD_pos : 0 < D := by
        have : 8 ≤ p ^ 3 := by calc 8 = 2 ^ 3 := by norm_num
                                    _ ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
        omega
      have hD_dvd : D ∣ K_sq ^ 2 - 1 := by rw [hKsq_sq]; exact dvd_sub_one_cube p k
      have hK_ge : max (D + 1) 4 ≤ K_sq := by
        apply max_le
        · have h1 : D + 1 = p ^ 3 := by
            have : 8 ≤ p ^ 3 := by calc 8 = 2 ^ 3 := by norm_num
                                        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
            omega
          rw [h1]
          exact Nat.pow_le_pow_right hp_pos (by omega)
        · calc 4 ≤ 2 ^ 6 := by norm_num
            _ ≤ p ^ 6 := Nat.pow_le_pow_left hp2 6
            _ ≤ p ^ (3 * k) := Nat.pow_le_pow_right hp_pos (by omega)
      -- Combine `euler_product_truncation` + `poly_euler_newton` + `splitting_field_trace_sum`.
      have heuler := euler_product_truncation p α χ hχ1 hχ_mul
        (fun n hn => sum_monicPolys_eq_zero_of_ge_three p g hord χ hχ_mul hχ_nt n hn) m
      have hhd : ∀ P ∈ S, 1 ≤ P.natDegree := by
        intro P hP
        simp only [S, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_monicPolys_iff] at hP
        rcases hP with ⟨d, ⟨hd1, _⟩, ⟨_, hdeg⟩, _⟩
        omega
      have hnewton := poly_euler_newton S Polynomial.natDegree hhd
        (fun P => χ (aeval α P)) ω₁ ω₂ m (by omega)
        (fun n hn => by rw [hpoly_fac]; exact heuler n hn)
      obtain ⟨E, _, _, _, i, f, hE_card, hf_deg, hf_mult, hN_sum, htrace_eq⟩ :=
        splitting_field_trace_sum p g hord χ hχ0 hχ1 hχ_mul k hk
      have hsum_eq : -(ω₁ ^ m + ω₂ ^ m) =
          ∑ γ : (GaloisField p 3)ˣ, ((Finset.univ.filter (fun x : E =>
            (f.eval x) ^ ((Q - 1) / D) = i γ.1)).card : ℂ) * χ γ.1 :=
        hnewton.trans htrace_eq
      -- Subtract `(Q / D)` from every fiber count using `∑ γ : Kˣ, χ γ.1 = 0`.
      have hχ_units_zero : ∑ γ : (GaloisField p 3)ˣ, χ γ.1 = 0 := by
        have h1 := sum_mul_char_eq_zero χ hχ_mul hχ_nt
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : GaloisField p 3)), hχ0, zero_add] at h1
        have hbij : ∑ γ : (GaloisField p 3)ˣ, χ γ.1 =
            ∑ z ∈ Finset.univ.erase (0 : GaloisField p 3), χ z := by
          refine Finset.sum_bij (fun γ _ => γ.1) ?_ ?_ ?_ ?_
          · intro γ _; exact Finset.mem_erase.mpr ⟨γ.ne_zero, Finset.mem_univ _⟩
          · intro a _ b _ h; exact Units.ext h
          · intro z hz; exact ⟨Units.mk0 z (Finset.ne_of_mem_erase hz), Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [hbij, h1]
      let N_cnt : (GaloisField p 3)ˣ → ℕ := fun γ =>
        (Finset.univ.filter (fun x : E => (f.eval x) ^ ((Q - 1) / D) = i γ.1)).card
      have hshift : -(ω₁ ^ m + ω₂ ^ m) =
          ∑ γ : (GaloisField p 3)ˣ, ((((N_cnt γ : ℝ) - (Q : ℝ) / (D : ℝ)) : ℝ) : ℂ) * χ γ.1 := by
        rw [hsum_eq]
        have hsub : ∑ γ : (GaloisField p 3)ˣ,
            ((((N_cnt γ : ℝ) - (Q : ℝ) / (D : ℝ)) : ℝ) : ℂ) * χ γ.1 =
            (∑ γ : (GaloisField p 3)ˣ, (N_cnt γ : ℂ) * χ γ.1) -
            (((Q : ℝ) / (D : ℝ) : ℝ) : ℂ) * ∑ γ : (GaloisField p 3)ˣ, χ γ.1 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro γ _
          push_cast; ring
        rw [hsub, hχ_units_zero, mul_zero, sub_zero]
      -- Apply Stepanov upper bound to every `γ : Kˣ`.
      let B : ℝ := (2 * (M : ℝ) + 2) * (K_sq : ℝ)
      have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
      have hstep_all : ∀ γ : (GaloisField p 3)ˣ, (N_cnt γ : ℝ) - (Q : ℝ) / (D : ℝ) ≤ B := by
        intro γ
        have hst := stepanov_count_le (E := E) (p := p) (e := m) (K_sq := K_sq) (D := D) (M := M)
          (by rw [hE_card, hKsq_sq]) hKsq_sq hD_pos hD_dvd hK_ge
          f hf_deg (by dsimp only [M]; omega) (i α) hf_mult (i γ.1)
          ((map_ne_zero_iff i i.injective).mpr γ.ne_zero)
        have hN_eq : (N_cnt γ : ℝ) =
            ((Finset.univ.filter (fun x : E => f.eval x ^ ((K_sq ^ 2 - 1) / D) = i γ.1)).card : ℝ) := by
          simp only [N_cnt, hKsq_sq]
        have hQ_eq : (Q : ℝ) = (K_sq ^ 2 : ℝ) := by exact_mod_cast hKsq_sq.symm
        rw [hN_eq, hQ_eq]
        linarith
      have habs_le : ∀ γ : (GaloisField p 3)ˣ,
          |(N_cnt γ : ℝ) - (Q : ℝ) / (D : ℝ)| ≤ 2 * B - ((N_cnt γ : ℝ) - (Q : ℝ) / (D : ℝ)) := by
        intro γ
        have hle := hstep_all γ
        rw [abs_le]
        constructor <;> linarith
      -- Total fiber count is `≥ Q - M` because `f` has at most `M` roots.
      have hf_ne0 : f ≠ 0 := by
        intro h0
        rw [h0, Polynomial.rootMultiplicity_zero] at hf_mult
        omega
      have hzero_card : (Finset.univ.filter (fun x : E => f.eval x = 0)).card ≤ M := by
        have hsub : Finset.univ.filter (fun x : E => f.eval x = 0) ⊆ f.roots.toFinset := by
          intro x hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne0, IsRoot.def]
          exact (Finset.mem_filter.mp hx).2
        calc (Finset.univ.filter (fun x : E => f.eval x = 0)).card
            ≤ f.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ f.roots.card := Multiset.toFinset_card_le _
          _ ≤ f.natDegree := Polynomial.card_roots' f
          _ ≤ M := hf_deg
      have hN_total_ge : (Q : ℝ) - (M : ℝ) ≤ ∑ γ : (GaloisField p 3)ˣ, (N_cnt γ : ℝ) := by
        have hnat : ∑ γ : (GaloisField p 3)ˣ, N_cnt γ +
            (Finset.univ.filter (fun x : E => f.eval x = 0)).card = Q := by
          rw [hN_sum]
          have hdisj : Disjoint (Finset.univ.filter (fun x : E => f.eval x ≠ 0))
              (Finset.univ.filter (fun x : E => f.eval x = 0)) := by
            rw [Finset.disjoint_filter]; intro x _ hne heq; exact hne heq
          have hunion : Finset.univ.filter (fun x : E => f.eval x ≠ 0) ∪
              Finset.univ.filter (fun x : E => f.eval x = 0) = Finset.univ := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]; exact Classical.em (f.eval x = 0) |>.symm
          have hcomp := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ, hE_card] at hcomp
          exact hcomp.symm
        have hreal : (∑ γ : (GaloisField p 3)ˣ, (N_cnt γ : ℝ)) +
            ((Finset.univ.filter (fun x : E => f.eval x = 0)).card : ℝ) = (Q : ℝ) := by
          exact_mod_cast hnat
        have hz_r : ((Finset.univ.filter (fun x : E => f.eval x = 0)).card : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast hzero_card
        linarith
      have hcard_units : Fintype.card (GaloisField p 3)ˣ = D := by
        rw [Fintype.card_units, hK_card]
      have hD_rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
      have htri : ‖ω₁ ^ m + ω₂ ^ m‖ ≤ ∑ γ : (GaloisField p 3)ˣ, |(N_cnt γ : ℝ) - (Q : ℝ) / (D : ℝ)| := by
        rw [← norm_neg, hshift]
        calc ‖∑ γ : (GaloisField p 3)ˣ, ((((N_cnt γ : ℝ) - (Q : ℝ) / (D : ℝ)) : ℝ) : ℂ) * χ γ.1‖
            ≤ ∑ γ : (GaloisField p 3)ˣ, ‖((((N_cnt γ : ℝ) - (Q : ℝ) / (D : ℝ)) : ℝ) : ℂ) * χ γ.1‖ :=
              norm_sum_le _ _
          _ = ∑ γ : (GaloisField p 3)ˣ, |(N_cnt γ : ℝ) - (Q : ℝ) / (D : ℝ)| := by
              apply Finset.sum_congr rfl; intro γ _
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hχ_norm γ.1 γ.ne_zero, mul_one]
      have hsum_abs : ∑ γ : (GaloisField p 3)ˣ, |(N_cnt γ : ℝ) - (Q : ℝ) / (D : ℝ)| ≤
          2 * (D : ℝ) * B + (M : ℝ) := by
        calc ∑ γ : (GaloisField p 3)ˣ, |(N_cnt γ : ℝ) - (Q : ℝ) / (D : ℝ)|
            ≤ ∑ γ : (GaloisField p 3)ˣ, (2 * B - ((N_cnt γ : ℝ) - (Q : ℝ) / (D : ℝ))) :=
              Finset.sum_le_sum (fun γ _ => habs_le γ)
          _ = (D : ℝ) * (2 * B + (Q : ℝ) / (D : ℝ)) - ∑ γ : (GaloisField p 3)ˣ, (N_cnt γ : ℝ) := by
              have hrew : ∀ γ : (GaloisField p 3)ˣ,
                  2 * B - ((N_cnt γ : ℝ) - (Q : ℝ) / (D : ℝ)) =
                  (2 * B + (Q : ℝ) / (D : ℝ)) - (N_cnt γ : ℝ) := fun _ => by ring
              simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                hcard_units, nsmul_eq_mul]
          _ = 2 * (D : ℝ) * B + (Q : ℝ) - ∑ γ : (GaloisField p 3)ˣ, (N_cnt γ : ℝ) := by
              have : (D : ℝ) * ((Q : ℝ) / (D : ℝ)) = (Q : ℝ) := mul_div_cancel₀ _ hD_rpos.ne'
              linarith
          _ ≤ 2 * (D : ℝ) * B + (M : ℝ) := by linarith
      have hK_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (3 * k) := by
        exact_mod_cast Nat.one_le_pow (3 * k) p hp_pos
      have hK_cast : (K_sq : ℝ) = (p : ℝ) ^ (3 * k) := by dsimp only [K_sq]; push_cast; rfl
      calc ‖ω₁ ^ (6 * k) + ω₂ ^ (6 * k)‖
          ≤ 2 * (D : ℝ) * B + (M : ℝ) := le_trans htri hsum_abs
        _ = 2 * (D : ℝ) * (2 * (M : ℝ) + 2) * (p : ℝ) ^ (3 * k) + (M : ℝ) := by
            dsimp only [B]; rw [hK_cast]; ring
        _ ≤ 2 * (D : ℝ) * (2 * (M : ℝ) + 2) * (p : ℝ) ^ (3 * k) + (M : ℝ) * (p : ℝ) ^ (3 * k) := by
            have hM_nn : (0 : ℝ) ≤ (M : ℝ) := by positivity
            nlinarith
        _ = C₀ * (p : ℝ) ^ (3 * k) := by dsimp only [C₀]; ring
    have hweil := power_sum_to_weil_bound (by omega : 1 ≤ p) hω_norm_prod C₀ 2 hpow_bound
    have hc1_neg : c 1 = -(ω₁ + ω₂) := by linear_combination hω_sum
    rw [hc1_neg, norm_neg]
    exact hweil

end KatzAndUltraflat

end Green84Proof

end

open Filter
open scoped ExponentialSum Finset Topology

namespace Green84

/-- `IsSignOn N f` says that $f$ takes only the values $\pm 1$ on $[N] = \{1, \dots, N\}$. -/
def IsSignOn (N : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ n ∈ Finset.Icc 1 N, f n = 1 ∨ f n = -1

/--
`fourierSum N f θ` is $\hat f(\theta) = \sum_{n=1}^{N} f(n) e(n\theta)$, with
$e(x) = e^{2\pi i x}$, the Fourier transform of the restriction of $f$ to $[N]$.
-/
noncomputable def fourierSum (N : ℕ) (f : ℕ → ℤ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (f n : ℂ) * e (n * θ)

/-- `signPoly ε z` is $P(z) = \sum_{k=0}^{n} \varepsilon_k z^k$, for `ε : Fin (n + 1) → ℤ`. -/
noncomputable def signPoly {n : ℕ} (ε : Fin (n + 1) → ℤ) (z : ℂ) : ℂ :=
  ∑ k : Fin (n + 1), (ε k : ℂ) * z ^ (k : ℕ)

/--
`fourierMod A r` is the Fourier coefficient $\sum_{a \in A} e(ar/q)$ of a set
$A \subset \mathbb{Z}/q\mathbb{Z}$ at $r \in \mathbb{Z}/q\mathbb{Z}$. The product $ar$ is
represented by its value in $\{0, \dots, q - 1\}$.
-/
noncomputable def fourierMod {q : ℕ} (A : Finset (ZMod q)) (r : ZMod q) : ℂ :=
  ∑ a ∈ A, e (((a * r).val : ℝ) / q)

/--
Is there a function $f : \{1, \dots, N\} \to \{-1, 1\}$ with $|\hat{f}(\theta)| \geq c\sqrt{N}$
for all $\theta$?

We read this as: is there an absolute constant $c > 0$ such that such an $f$ exists for all
sufficiently large $N$? It cannot hold for all $N$: for $N = 2$,
$\hat f(\theta) = e(\theta)(f(1) + f(2)e(\theta))$ vanishes for some $\theta$. The answer is yes
[BBMST20], see `green_84.variants.bbmst`.
-/
@[category research solved, question, AMS 5 42]
theorem green_84 :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∃ f : ℕ → ℤ, IsSignOn N f ∧
      ∀ θ : ℝ, c * √N ≤ ‖fourierSum N f θ‖ := by
  sorry

/--
**Flat Littlewood polynomials exist.** There are constants $\Delta > \delta > 0$ such that, for
all $n \ge 2$, there is a polynomial $P(z) = \sum_{k=0}^{n} \varepsilon_k z^k$ with
$\varepsilon_k \in \{-1, 1\}$ such that $\delta\sqrt{n} \le |P(z)| \le \Delta\sqrt{n}$ for all
$z \in \mathbb{C}$ with $|z| = 1$ [BBMST20, Theorem 1.1].

With $N = n + 1$ and $f(m) = \varepsilon_{m-1}$, one has $|\hat f(\theta)| = |P(e(\theta))|$, so
this answers `green_84` for all $N \ge 3$.
-/
@[category research solved, AMS 5 30 42]
theorem green_84.variants.bbmst :
    ∃ δ Δ : ℝ, 0 < δ ∧ δ < Δ ∧ ∀ n : ℕ, 2 ≤ n → ∃ ε : Fin (n + 1) → ℤ,
      (∀ k, ε k = 1 ∨ ε k = -1) ∧
        ∀ z : ℂ, ‖z‖ = 1 → δ * √n ≤ ‖signPoly ε z‖ ∧ ‖signPoly ε z‖ ≤ Δ * √n := by
  sorry

/--
Littlewood's problem asks "whether there is in fact such a polynomial with
$|P(z)| = (1 + o(1))\sqrt{N}$ always"; [Gr24] adds that "the answer to this may well be no".

We read it as for `green_84`: for every $\varepsilon > 0$ and all sufficiently large $N$ there is
$f : [N] \to \{-1, 1\}$ with $\bigl||\hat f(\theta)| - \sqrt{N}\bigr| \le \varepsilon\sqrt{N}$ for
all $\theta$. With unimodular complex coefficients in place of $\pm 1$ such polynomials exist,
by Kahane's theorem `Erdos230.erdos_230.variants.ultraflat`. For $\pm 1$ coefficients the upper
half holds: for every $\eta > 0$ and all large $N$ some choice gives $\max_\theta |\hat f(\theta)|
\le (1 + \eta)\sqrt{N}$ [OAI26a, Theorem 1.1] (which answers `Erdos1150.erdos_1150`), but that
theorem gives no lower bound for $|\hat f|$.
-/
@[category research open, question, AMS 5 30 42]
theorem green_84.variants.littlewood :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∃ f : ℕ → ℤ, IsSignOn N f ∧
      ∀ θ : ℝ, |‖fourierSum N f θ‖ - √N| ≤ ε * √N := by
  sorry

/--
The merit factor problem of Golay: "it is conjectured ... that
$\int_0^1 |P(z)|^4 \, dz \geq (1 + c)N^2$ for some universal $c > 0$" [Gr24], for every
polynomial $P(z) = \sum_{i=0}^{N-1} \varepsilon_i z^i$ with $\pm 1$ coefficients, where
$z = e(\theta)$. Since $|P(e(\theta))| = |\hat f(\theta)|$ for $f(n) = \varepsilon_{n-1}$, we
integrate $|\hat f|^4$.

We require $N \ge 2$, since for $N = 1$ the integral equals $1 = N^2$. The integral is
$N^2(1 + 1/F)$, where $F$ is the merit factor of the coefficient sequence [JKS13], so the
conjecture says that the merit factor of binary sequences is bounded.

[Gr24] lists this as open. The conjecture is false: the largest merit factor of a binary sequence
of length $N$ tends to infinity as $N \to \infty$ [OAI26a, Corollary 8.1], a consequence of
[OAI26a, Theorem 1.1], which answers `Erdos1150.erdos_1150`. [OAI26a] is a 2026 preprint.
-/
@[category research solved, AMS 5 42]
theorem green_84.variants.golay :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ f : ℕ → ℤ, IsSignOn N f →
      (1 + c) * (N : ℝ) ^ 2 ≤ ∫ θ in (0 : ℝ)..1, ‖fourierSum N f θ‖ ^ 4 := by
  sorry

section
open scoped Classical

private lemma transport_card_and_fourier {q1 q2 : ℕ} (h : q1 = q2) (B : Finset (ZMod q1)) :
    #(h ▸ B) = #B ∧ ∀ r : ZMod q2, r ≠ 0 → ∃ r' : ZMod q1, r' ≠ 0 ∧ fourierMod (h ▸ B) r = fourierMod B r' := by
  subst h
  exact ⟨rfl, fun r hr => ⟨r, hr, rfl⟩⟩

/-- For every prime `p ≥ 3`, there exists a subset `A ⊆ ZMod (p^3 - 1)` of cardinality `p`
    whose nontrivial Fourier coefficients all have norm at most `2 * √p`. -/
private lemma exists_ultraflat_subset_for_prime (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ A : Finset (ZMod (p ^ 3 - 1)),
      A.card = p ∧
      ∀ r : ZMod (p ^ 3 - 1), r ≠ 0 → ‖fourierMod A r‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p 3) := Fintype.ofFinite _
  set q := p ^ 3 - 1 with hq_def
  have hq_ge : 26 ≤ q := by
    have : 27 ≤ p ^ 3 := by calc 27 = 3 ^ 3 := by norm_num
                                _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
    omega
  have : NeZero q := ⟨by omega⟩
  have hK_card : Fintype.card (GaloisField p 3) = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 3 (by norm_num)
  have hKu_card : Fintype.card (GaloisField p 3)ˣ = q := by
    rw [Fintype.card_units, hK_card]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField p 3)ˣ)
  have hord : orderOf g = q := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hKu_card]
  have hgq : g ^ q = 1 := by
    rw [← hord, pow_orderOf_eq_one]
  -- Discrete log equivalence `gPow : ZMod q ≃ (GaloisField p 3)ˣ`.
  let gPowFun : ZMod q → (GaloisField p 3)ˣ := fun k => g ^ k.val
  have hgPow_inj : Function.Injective gPowFun := by
    intro a b hab
    have hlt_le : ∀ u v : ZMod q, u.val ≤ v.val → g ^ u.val = g ^ v.val → u = v := by
      intro u v huv heq
      have hpow : g ^ (v.val - u.val) = 1 := by
        have h1 : g ^ u.val * g ^ (v.val - u.val) = g ^ u.val * 1 := by
          rw [mul_one, ← pow_add, Nat.add_sub_cancel' huv]; exact heq.symm
        exact mul_left_cancel h1
      have hdvd : q ∣ v.val - u.val := by
        have h1 : orderOf g ∣ v.val - u.val := orderOf_dvd_of_pow_eq_one hpow
        rwa [hord] at h1
      have hzero : v.val - u.val = 0 := by
        rcases hdvd with ⟨c, hc⟩
        have hv : v.val < q := v.val_lt
        rcases Nat.eq_zero_or_pos c with rfl | hc_pos
        · simpa using hc
        · have : q ≤ q * c := Nat.le_mul_of_pos_right q hc_pos
          omega
      have hval_eq : u.val = v.val := by omega
      exact (ZMod.val_injective q) hval_eq
    rcases le_total a.val b.val with h | h
    · exact hlt_le a b h hab
    · exact (hlt_le b a h hab.symm).symm
  have hcard_eq : Fintype.card (ZMod q) = Fintype.card (GaloisField p 3)ˣ := by
    rw [ZMod.card, hKu_card]
  let gPow : ZMod q ≃ (GaloisField p 3)ˣ :=
    Equiv.ofBijective gPowFun ((Fintype.bijective_iff_injective_and_card gPowFun).mpr ⟨hgPow_inj, hcard_eq⟩)
  have hgPow_add : ∀ a b : ZMod q, gPow (a + b) = gPow a * gPow b := by
    intro a b
    change g ^ (a + b).val = g ^ a.val * g ^ b.val
    rw [← pow_add, ZMod.val_add]
    have hdiv := Nat.div_add_mod (a.val + b.val) q
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hgq, one_pow, one_mul]
  let dlog : (GaloisField p 3)ˣ → ZMod q := gPow.symm
  have hdlog_mul : ∀ u v : (GaloisField p 3)ˣ, dlog (u * v) = dlog u + dlog v := by
    intro u v
    apply gPow.injective
    rw [Equiv.apply_symm_apply, hgPow_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hdlog_one : dlog 1 = 0 := by
    apply gPow.injective
    rw [Equiv.apply_symm_apply]
    symm
    change g ^ (0 : ZMod q).val = 1
    simp
  have hdlog_g : dlog g = 1 := by
    apply gPow.injective
    rw [Equiv.apply_symm_apply]
    symm
    change g ^ (1 : ZMod q).val = g
    have : Fact (1 < q) := ⟨by omega⟩
    rw [ZMod.val_one q, pow_one]
  -- Every `algebraMap (ZMod p) (GaloisField p 3) x + g` is nonzero!
  let α : GaloisField p 3 := (g : GaloisField p 3)
  have hα_ne : α ≠ 0 := g.ne_zero
  have hx_add_ne : ∀ x : ZMod p, algebraMap (ZMod p) (GaloisField p 3) x + α ≠ 0 := by
    intro x h0
    have h1 : Green84Proof.basisEquivGF3 p g hord (0, 1, x) =
        Green84Proof.basisEquivGF3 p g hord (0, 0, 0) := by
      simp only [Green84Proof.basisEquivGF3_apply, map_zero, zero_mul, zero_add, map_one, one_mul]
      simpa only [add_comm, α] using h0
    have h2 := (Green84Proof.basisEquivGF3 p g hord).injective h1
    have h3 : (1 : ZMod p) = 0 := congrArg (fun t => t.2.1) h2
    exact one_ne_zero h3
  let emb : ZMod p → ZMod q := fun x =>
    dlog (Units.mk0 (algebraMap (ZMod p) (GaloisField p 3) x + α) (hx_add_ne x))
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    have h1 : Units.mk0 (algebraMap (ZMod p) (GaloisField p 3) x + α) (hx_add_ne x) =
        Units.mk0 (algebraMap (ZMod p) (GaloisField p 3) y + α) (hx_add_ne y) :=
      gPow.symm.injective hxy
    have h2 : algebraMap (ZMod p) (GaloisField p 3) x + α =
        algebraMap (ZMod p) (GaloisField p 3) y + α := congrArg Units.val h1
    exact (algebraMap (ZMod p) (GaloisField p 3)).injective (add_right_cancel h2)
  refine ⟨Finset.univ.image emb, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, ZMod.card]
  · intro r hr
    let χ : GaloisField p 3 → ℂ := fun z =>
      if hz : z = 0 then 0 else e (((dlog (Units.mk0 z hz) * r).val : ℝ) / q)
    have hχ0 : χ 0 = 0 := by simp [χ]
    have hχ1 : χ 1 = 1 := by
      simp only [χ, one_ne_zero, ↓reduceDIte]
      have hu : Units.mk0 (1 : GaloisField p 3) one_ne_zero = 1 := by ext; rfl
      rw [hu, hdlog_one, zero_mul, ZMod.val_zero, Nat.cast_zero, zero_div]
      exact Green84Proof.additiveChar_zero
    have hχ_mul : ∀ a b, χ (a * b) = χ a * χ b := by
      intro a b
      by_cases ha : a = 0
      · subst ha; simp [hχ0]
      · by_cases hb : b = 0
        · subst hb; simp [hχ0]
        · have hab : a * b ≠ 0 := mul_ne_zero ha hb
          simp only [χ, ha, hb, hab, ↓reduceDIte]
          have hu : Units.mk0 (a * b) hab = Units.mk0 a ha * Units.mk0 b hb := by ext; rfl
          rw [hu, hdlog_mul, add_mul]
          exact Green84Proof.additiveChar_zmod_add _ _
    have hχ_norm : ∀ z : GaloisField p 3, z ≠ 0 → ‖χ z‖ = 1 := by
      intro z hz
      simp only [χ, hz, ↓reduceDIte]
      exact Green84Proof.norm_additiveChar _
    have hχ_nt : ∃ a : GaloisField p 3, a ≠ 0 ∧ χ a ≠ 1 := by
      refine ⟨α, hα_ne, ?_⟩
      simp only [χ, hα_ne, ↓reduceDIte]
      have hu : Units.mk0 α hα_ne = g := by ext; rfl
      rw [hu, hdlog_g, one_mul]
      have hr_pos : 0 < r.val := Nat.pos_of_ne_zero (fun h0 => hr ((ZMod.val_eq_zero r).mp h0))
      have hr_lt : r.val < q := r.val_lt
      have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      apply Green84Proof.additiveChar_ne_one_of_pos_lt_one
      · exact div_pos (Nat.cast_pos.mpr hr_pos) hq_rpos
      · rw [div_lt_one hq_rpos]; exact_mod_cast hr_lt
    have hf_eq : fourierMod (Finset.univ.image emb) r =
        ∑ x : ZMod p, χ (algebraMap (ZMod p) (GaloisField p 3) x + α) := by
      dsimp only [fourierMod]
      rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
      apply Finset.sum_congr rfl
      intro x _
      simp only [χ, hx_add_ne x, ↓reduceDIte, emb]
    rw [hf_eq]
    exact Green84Proof.katz_char_sum_bound p g hord χ hχ0 hχ1 hχ_mul hχ_norm hχ_nt

/--
[Gr24]: "I am not sure if it known whether or not there exists, for infinitely many $q$, a subset
$A \subset \mathbb{Z}/q\mathbb{Z}$ of size $\sim q^{1/3}$, all of whose nontrivial Fourier
coefficients have size $O(q^{1/6})$."

We read $\sim$ as asymptotic equality, $|A_q| / q^{1/3} \to 1$ as $q \to \infty$ in an infinite set
$Q$, and the $O(q^{1/6})$ bound as uniform in $q \in Q$. [Gr24] notes that $O(q^{1/6} \log q)$
follows easily from a random construction.
-/
@[category research solved, question, AMS 5 11 42]
theorem green_84.variants.ultraflat_mod :
    ∃ Q : Set ℕ, Q.Infinite ∧ ∃ C : ℝ, ∃ A : (q : ℕ) → Finset (ZMod q),
      Tendsto (fun q ↦ (#(A q) : ℝ) / (q : ℝ) ^ ((1 : ℝ) / 3))
        (atTop ⊓ Filter.principal Q) (𝓝 1) ∧
      ∀ q ∈ Q, ∀ r : ZMod q, r ≠ 0 → ‖fourierMod (A q) r‖ ≤ C * (q : ℝ) ^ ((1 : ℝ) / 6) := by
  let Q : Set ℕ := {q : ℕ | ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ q = p ^ 3 - 1}
  have hQ_inf : Q.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max N 3 + 1)
    have hp3 : 3 ≤ p := by omega
    have hgt : N < p ^ 3 - 1 := by
      have hpN : N + 1 ≤ p := by omega
      have hp3_eq : p ^ 3 = p * p * p := by ring
      have hlt : p + 1 < p ^ 3 := by nlinarith
      omega
    exact ⟨p ^ 3 - 1, ⟨p, hp_prime, hp3, rfl⟩, hgt⟩
  -- For each `q ∈ Q`, choose `A q` from `exists_ultraflat_subset_for_prime`.
  let A : (q : ℕ) → Finset (ZMod q) := fun q =>
    if hq : q ∈ Q then
      let p := hq.choose
      have hp : p.Prime ∧ 3 ≤ p ∧ q = p ^ 3 - 1 := hq.choose_spec
      hp.2.2.symm ▸ (exists_ultraflat_subset_for_prime p hp.1 hp.2.1).choose
    else ∅
  have hA_props : ∀ q (hq : q ∈ Q),
      let p := hq.choose
      p.Prime ∧ 3 ≤ p ∧ q = p ^ 3 - 1 ∧
      #(A q) = p ∧
      ∀ r : ZMod q, r ≠ 0 → ‖fourierMod (A q) r‖ ≤ 2 * Real.sqrt (p : ℝ) := by
    intro q hq
    set p := hq.choose
    have hp : p.Prime ∧ 3 ≤ p ∧ q = p ^ 3 - 1 := hq.choose_spec
    have hex := (exists_ultraflat_subset_for_prime p hp.1 hp.2.1).choose_spec
    have htr := transport_card_and_fourier hp.2.2.symm (exists_ultraflat_subset_for_prime p hp.1 hp.2.1).choose
    have hAq : A q = hp.2.2.symm ▸ (exists_ultraflat_subset_for_prime p hp.1 hp.2.1).choose := by
      simp only [A, hq, ↓reduceDIte]
    refine ⟨hp.1, hp.2.1, hp.2.2, ?_, ?_⟩
    · rw [hAq, htr.1, hex.1]
    · intro r hr
      rw [hAq]
      rcases htr.2 r hr with ⟨r', hr', heq⟩
      rw [heq]
      exact hex.2 r' hr'
  refine ⟨Q, hQ_inf, 3, A, ?_, ?_⟩
  · -- Prove `Tendsto (fun q ↦ (#(A q) : ℝ) / (q : ℝ) ^ (1 / 3)) (atTop ⊓ Filter.principal Q) (𝓝 1)`.
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
    refine ⟨Nat.ceil (1 / ε) + 1, fun q hq_ge hq => ?_⟩
    rcases hA_props q hq with ⟨_, hp3, hq_eq, hcard, _⟩
    set p := hq.choose
    have hq_ge26 : 26 ≤ q := by
      have : 27 ≤ p ^ 3 := by calc 27 = 3 ^ 3 := by norm_num
                                  _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
      omega
    have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqr_pos : (0 : ℝ) < (q : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hq_rpos _
    set x : ℝ := (p : ℝ) / (q : ℝ) ^ ((1 : ℝ) / 3)
    have hx_cube : x ^ 3 = 1 + 1 / (q : ℝ) := by
      dsimp only [x]
      rw [div_pow, ← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul hq_rpos.le]
      norm_num
      have hp3_eq : (p : ℝ) ^ 3 = (q : ℝ) + 1 := by
        have : p ^ 3 = q + 1 := by omega
        exact_mod_cast this
      rw [hp3_eq, add_div, div_self hq_rpos.ne', one_div]
    have hx_ge1 : 1 ≤ x := by
      have hx_nn : 0 ≤ x := div_nonneg (Nat.cast_nonneg p) hqr_pos.le
      have h1 : (1 : ℝ) ^ 3 ≤ x ^ 3 := by rw [one_pow, hx_cube]; linarith [div_pos one_pos hq_rpos]
      exact (pow_le_pow_iff_left₀ (by norm_num) hx_nn (by norm_num : 3 ≠ 0)).mp h1
    have hsub_le : x - 1 ≤ 1 / (q : ℝ) := by
      have hfac : (x - 1) * (x ^ 2 + x + 1) = 1 / (q : ℝ) := by
        have : (x - 1) * (x ^ 2 + x + 1) = x ^ 3 - 1 := by ring
        rw [this, hx_cube]; ring
      have hge1 : 1 ≤ x ^ 2 + x + 1 := by nlinarith
      nlinarith
    rw [Real.dist_eq, hcard, abs_of_nonneg (by linarith : 0 ≤ x - 1)]
    have hceil : 1 / ε < (q : ℝ) := by
      have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq_ge
      linarith
    have hinv : 1 / (q : ℝ) < ε := by
      rw [div_lt_iff₀ hq_rpos]
      have hmul := (div_lt_iff₀ hε).mp hceil
      linarith
    linarith
  · -- Prove `∀ q ∈ Q, ∀ r : ZMod q, r ≠ 0 → ‖fourierMod (A q) r‖ ≤ 3 * q ^ (1 / 6)`.
    intro q hq r hr
    rcases hA_props q hq with ⟨_, hp3, hq_eq, _, hbound⟩
    set p := hq.choose
    refine le_trans (hbound r hr) ?_
    have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_ge26 : 26 ≤ q := by
      have : 27 ≤ p ^ 3 := by calc 27 = 3 ^ 3 := by norm_num
                                  _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
      omega
    have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLHS_nn : 0 ≤ 2 * Real.sqrt (p : ℝ) := by positivity
    have hRHS_nn : 0 ≤ 3 * (q : ℝ) ^ ((1 : ℝ) / 6) := by positivity
    rw [← pow_le_pow_iff_left₀ hLHS_nn hRHS_nn (by norm_num : 6 ≠ 0)]
    have hL6 : (2 * Real.sqrt (p : ℝ)) ^ 6 = 64 * (p : ℝ) ^ 3 := by
      have hsq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_rpos.le
      calc (2 * Real.sqrt (p : ℝ)) ^ 6 = 64 * ((Real.sqrt (p : ℝ)) ^ 2) ^ 3 := by ring
        _ = 64 * (p : ℝ) ^ 3 := by rw [hsq]
    have hR6 : (3 * (q : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = 729 * (q : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / 6)) 6,
        ← Real.rpow_mul hq_rpos.le]
      norm_num
    rw [hL6, hR6]
    have hp3_eq : (p : ℝ) ^ 3 = (q : ℝ) + 1 := by
      have : p ^ 3 = q + 1 := by omega
      exact_mod_cast this
    have hq_r26 : (26 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge26
    linarith


end

end Green84
