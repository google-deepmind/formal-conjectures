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

public import FormalConjecturesForMathlib.NumberTheory.Oeis190969.SplitPrimePartC1

@[expose] public section

namespace A190969Mod

open Polynomial Finset A190969Mod.K7

/-! ### Part C3: 2-torsion involution $\tau$, equivariance on `pt`, and reciprocal polynomials -/

noncomputable def aC (c : K7) : RatFunc K7 :=
  algebraMap (Polynomial K7) (RatFunc K7) (C c)

noncomputable def aX : RatFunc K7 :=
  algebraMap (Polynomial K7) (RatFunc K7) X

private lemma aX_ne_zero : aX ≠ 0 := by
  intro h0
  have h1 : (X : Polynomial K7) = 0 := RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm)
  exact X_ne_zero h1

private lemma aC_ne_zero {c : K7} (hc : c ≠ 0) : aC c ≠ 0 := by
  intro h0
  have h1 : C c = (0 : Polynomial K7) := RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm)
  exact hc (Polynomial.C_eq_zero.mp h1)

/-- Scaled reciprocal polynomial $\mathrm{revSu}(d, P)(X) = \sum_{k=0}^d P_{d-k} (\sqrt{u})^k X^k$. -/
noncomputable def revSu (d : ℕ) (P : Polynomial K7) : Polynomial K7 :=
  ∑ k ∈ Finset.range (d + 1), C (P.coeff (d - k) * suK7 ^ k) * X ^ k

lemma coeff_revSu (d : ℕ) (P : Polynomial K7) (j : ℕ) :
    (revSu d P).coeff j = if j ≤ d then P.coeff (d - j) * suK7 ^ j else 0 := by
  unfold revSu
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      (C (P.coeff (d - k) * suK7 ^ k) * X ^ k).coeff j =
        if k = j then P.coeff (d - j) * suK7 ^ j else 0 := by
    intro k _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (d + 1)) j]
  simp [Finset.mem_range]

lemma natDegree_revSu_le (d : ℕ) (P : Polynomial K7) : (revSu d P).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_revSu, if_neg (by omega)]

/-- Ring homomorphism `Polynomial K7 →+* RatFunc K7` sending $X \mapsto 1 / (\sqrt{u} X)$. -/
noncomputable def evalTauPoly : Polynomial K7 →+* RatFunc K7 :=
  Polynomial.eval₂RingHom (algebraMap K7 (RatFunc K7)) ((aC suK7 * aX)⁻¹)

private lemma algebraMap_K7_RatFunc_eq_aC (c : K7) :
    algebraMap K7 (RatFunc K7) c = aC c := by
  simp only [aC, IsScalarTower.algebraMap_apply K7 (Polynomial K7) (RatFunc K7),
    Polynomial.algebraMap_eq]

private lemma evalTauPoly_C (c : K7) : evalTauPoly (C c) = aC c := by
  change Polynomial.eval₂ (algebraMap K7 (RatFunc K7)) ((aC suK7 * aX)⁻¹) (C c) = aC c
  rw [Polynomial.eval₂_C, algebraMap_K7_RatFunc_eq_aC]

private lemma evalTauPoly_X : evalTauPoly X = (aC suK7 * aX)⁻¹ := by
  change Polynomial.eval₂ (algebraMap K7 (RatFunc K7)) ((aC suK7 * aX)⁻¹) X = (aC suK7 * aX)⁻¹
  rw [Polynomial.eval₂_X]

private lemma poly_alg_ne_zero_of_eval_zero_c2 {D : Polynomial K7} (hD : D.eval 0 ≠ 0) :
    algebraMap (Polynomial K7) (RatFunc K7) D ≠ 0 := by
  intro h0
  have hD0 : D = 0 := RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm)
  rw [hD0, Polynomial.eval_zero] at hD
  exact hD rfl

lemma mul_evalTauPoly_eq_revSu (d : ℕ) (P : Polynomial K7) (hdeg : P.natDegree ≤ d) :
    (aC suK7 * aX) ^ d * evalTauPoly P = algebraMap (Polynomial K7) (RatFunc K7) (revSu d P) := by
  have hP : P = ∑ k ∈ Finset.range (d + 1), C (P.coeff k) * X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hdeg)
  conv_lhs => rw [hP]
  simp only [revSu, map_sum, map_mul, map_pow, evalTauPoly_C, evalTauPoly_X, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : d + 1 - 1 - k = d - k := by omega
  rw [hsub]
  have hne : aC suK7 * aX ≠ 0 := mul_ne_zero (aC_ne_zero suK7_ne_zero) aX_ne_zero
  simp only [aC, aX]
  have hsplit : (algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
      algebraMap (Polynomial K7) (RatFunc K7) X) ^ d =
      (algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
        algebraMap (Polynomial K7) (RatFunc K7) X) ^ k *
      (algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
        algebraMap (Polynomial K7) (RatFunc K7) X) ^ (d - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkd]
  rw [hsplit, inv_pow]
  have hcancel : (algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
      algebraMap (Polynomial K7) (RatFunc K7) X) ^ (d - k) *
      ((algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
        algebraMap (Polynomial K7) (RatFunc K7) X) ^ (d - k))⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero (d - k) hne)
  calc (algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
          algebraMap (Polynomial K7) (RatFunc K7) X) ^ k *
        (algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
          algebraMap (Polynomial K7) (RatFunc K7) X) ^ (d - k) *
        (algebraMap (Polynomial K7) (RatFunc K7) (C (P.coeff (d - k))) *
          ((algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
            algebraMap (Polynomial K7) (RatFunc K7) X) ^ (d - k))⁻¹)
      = algebraMap (Polynomial K7) (RatFunc K7) (C (P.coeff (d - k))) *
        (algebraMap (Polynomial K7) (RatFunc K7) (C suK7)) ^ k *
        (algebraMap (Polynomial K7) (RatFunc K7) X) ^ k *
        ((algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
          algebraMap (Polynomial K7) (RatFunc K7) X) ^ (d - k) *
          ((algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
            algebraMap (Polynomial K7) (RatFunc K7) X) ^ (d - k))⁻¹) := by ring
    _ = algebraMap (Polynomial K7) (RatFunc K7) (C (P.coeff (d - k))) *
        (algebraMap (Polynomial K7) (RatFunc K7) (C suK7)) ^ k *
        (algebraMap (Polynomial K7) (RatFunc K7) X) ^ k := by rw [hcancel, mul_one]

lemma evalTauPoly_injective : Function.Injective evalTauPoly := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hPne
  have hrev := mul_evalTauPoly_eq_revSu P.natDegree P (le_refl _)
  rw [hP, mul_zero] at hrev
  have hrev0 : revSu P.natDegree P = 0 :=
    RatFunc.algebraMap_injective K7 (hrev.symm.trans (map_zero _).symm)
  have hc0 := congrArg (fun Q : Polynomial K7 => Q.coeff 0) hrev0
  rw [coeff_revSu, if_pos (Nat.zero_le _), Nat.sub_zero, pow_zero, mul_one,
    Polynomial.coeff_zero] at hc0
  exact Polynomial.leadingCoeff_ne_zero.mpr hPne hc0

/-- Rational-function involution $\tau : K_7(X) \to K_7(X)$ sending $X \mapsto 1 / (\sqrt{u} X)$. -/
noncomputable def tauRat : RatFunc K7 →+* RatFunc K7 :=
  IsFractionRing.lift evalTauPoly_injective

lemma tauRat_algebraMap (P : Polynomial K7) :
    tauRat (algebraMap (Polynomial K7) (RatFunc K7) P) = evalTauPoly P :=
  IsFractionRing.lift_algebraMap evalTauPoly_injective P

lemma tauRat_aC (c : K7) : tauRat (aC c) = aC c := by
  simp only [aC, tauRat_algebraMap, evalTauPoly_C]

lemma tauRat_aX : tauRat aX = (aC suK7 * aX)⁻¹ := by
  simp only [aX, tauRat_algebraMap, evalTauPoly_X]

lemma tauRat_F_rat : tauRat F_rat = F_rat * ((aC suK7 * aX ^ 2)⁻¹) ^ 2 := by
  have hF : F_rat = (1 - aX ^ 2) * (1 - aC uK7 * aX ^ 2) := by
    simp [F_rat, F_poly, aX, aC]
  have hsu2 : aC suK7 ^ 2 = aC uK7 := by
    simp only [aC, ← map_pow, suK7_sq]
  have hsu_ne : aC suK7 ≠ 0 := aC_ne_zero suK7_ne_zero
  have hX_ne : aX ≠ 0 := aX_ne_zero
  rw [hF, map_mul, map_sub, map_sub, map_one, map_mul, map_pow, tauRat_aX, tauRat_aC]
  field_simp [hsu_ne, hX_ne]
  rw [hsu2]; ring

/-- Ring homomorphism $\tau : \mathrm{QuadF} \to \mathrm{QuadF}$ sending
$X \mapsto 1/(\sqrt{u} X)$ and $y \mapsto -y/(\sqrt{u} X^2)$. -/
noncomputable def tauQuadF : QuadF →+* QuadF where
  toFun q := ⟨tauRat q.c0, tauRat q.c1 * (-(aC suK7 * aX ^ 2)⁻¹)⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp [map_add]
    · simp [map_add]; ring
  map_mul' a b := by
    ext
    · simp only [QuadF.mul_c0, map_add, map_mul, tauRat_F_rat]; ring
    · simp only [QuadF.mul_c1, map_add, map_mul]; ring

@[simp] lemma tauQuadF_c0 (q : QuadF) : (tauQuadF q).c0 = tauRat q.c0 := rfl

@[simp] lemma tauQuadF_c1 (q : QuadF) :
    (tauQuadF q).c1 = tauRat q.c1 * (-(aC suK7 * aX ^ 2)⁻¹) := rfl

lemma tauQuadF_ofRat (r : RatFunc K7) :
    tauQuadF (QuadF.ofRat r) = QuadF.ofRat (tauRat r) := by
  ext <;> simp

lemma tauQuadF_uQuadF : tauQuadF uQuadF = uQuadF := by
  simp only [uQuadF, tauQuadF_ofRat]
  exact congrArg QuadF.ofRat (tauRat_aC uK7)

noncomputable def suQuadF : QuadF := QuadF.ofRat (aC suK7)

lemma suQuadF_sq : suQuadF ^ 2 = uQuadF := by
  ext
  · rw [sq, QuadF.mul_c0]
    simp only [suQuadF, uQuadF, aC, QuadF.ofRat_c0, QuadF.ofRat_c1, mul_zero, add_zero]
    rw [← map_mul, ← map_mul, ← sq, suK7_sq]
  · simp [suQuadF, uQuadF, sq]

lemma suQuadF_ne_zero : suQuadF ≠ 0 := by
  intro h0
  exact aC_ne_zero suK7_ne_zero (congrArg QuadF.c0 h0)

/-- The 2-torsion translation $\sigma(X, Y) = (1/(\sqrt{u} X), -Y/(\sqrt{u} X^2))$ in `QuadF`. -/
noncomputable def sigmaQuadF (P : QuadF × QuadF) : QuadF × QuadF :=
  ((suQuadF * P.1)⁻¹, -P.2 / (suQuadF * P.1 ^ 2))

/-- Rational Euler addition on `QuadF × QuadF`. -/
noncomputable def eulerAddQuadF (P Q : QuadF × QuadF) : QuadF × QuadF :=
  let D : QuadF := 1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2
  ((P.1 * Q.2 + Q.1 * P.2) / D,
   (P.2 * Q.2 * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2) -
     P.1 * Q.1 * ((1 + uQuadF) * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2) -
       2 * uQuadF * (P.1 ^ 2 + Q.1 ^ 2))) / D ^ 2)

lemma eulerAddQuadF_comm (P Q : QuadF × QuadF) : eulerAddQuadF P Q = eulerAddQuadF Q P := by
  apply Prod.ext <;> simp only [eulerAddQuadF] <;> congr 1 <;> ring

lemma addPt_qX (P Q : Pt) : (addPt P Q).qX = (eulerAddQuadF (P.qX, P.qY) (Q.qX, Q.qY)).1 := rfl

lemma addPt_qY (P Q : Pt) : (addPt P Q).qY = (eulerAddQuadF (P.qX, P.qY) (Q.qX, Q.qY)).2 := rfl

lemma tauQuadF_eulerAddQuadF (P Q : QuadF × QuadF) :
    (tauQuadF (eulerAddQuadF P Q).1, tauQuadF (eulerAddQuadF P Q).2) =
      eulerAddQuadF (tauQuadF P.1, tauQuadF P.2) (tauQuadF Q.1, tauQuadF Q.2) := by
  apply Prod.ext
  · simp only [eulerAddQuadF, map_div₀, map_add, map_sub, map_mul, map_pow, map_one,
      tauQuadF_uQuadF]
  · simp only [eulerAddQuadF, map_div₀, map_add, map_sub, map_mul, map_pow, map_one,
      map_ofNat, tauQuadF_uQuadF]

lemma tauQuadF_onePt :
    (tauQuadF onePt.qX, tauQuadF onePt.qY) = sigmaQuadF (onePt.qX, onePt.qY) := by
  have hsuX : suQuadF * onePt.qX = QuadF.ofRat (aC suK7 * aX) := by
    ext <;> simp [suQuadF, onePt, aX]
  have hsuX2 : suQuadF * onePt.qX ^ 2 = QuadF.ofRat (aC suK7 * aX ^ 2) := by
    ext <;> simp [suQuadF, onePt, aX, sq]
  apply Prod.ext
  · dsimp only [sigmaQuadF]
    rw [hsuX, QuadF.inv_ofRat]
    change tauQuadF (QuadF.ofRat aX) = _
    rw [tauQuadF_ofRat, tauRat_aX]
  · dsimp only [sigmaQuadF]
    rw [hsuX2, div_eq_mul_inv, QuadF.inv_ofRat]
    ext
    · simp only [onePt, tauQuadF_c0, QuadF.mul_c0, QuadF.neg_c0, QuadF.y_c0,
        QuadF.ofRat_c0, QuadF.ofRat_c1, map_zero, zero_mul, mul_zero, add_zero, neg_zero]
    · simp only [onePt, tauQuadF_c1, QuadF.mul_c1, QuadF.neg_c0, QuadF.neg_c1, QuadF.y_c0,
        QuadF.y_c1, QuadF.ofRat_c0, QuadF.ofRat_c1, map_one, one_mul, zero_mul, neg_zero,
        zero_add, neg_one_mul]

lemma tauQuadF_phiPt :
    (tauQuadF phiPt.qX, tauQuadF phiPt.qY) = (phiPt.qX, phiPt.qY) := by
  have hsu_ne : aC suK7 ≠ 0 := aC_ne_zero suK7_ne_zero
  have hX_ne : aX ≠ 0 := aX_ne_zero
  have hD_ne : 1 + aC suK7 * aX ^ 2 ≠ 0 := by
    have : 1 + aC suK7 * aX ^ 2 = algebraMap (Polynomial K7) (RatFunc K7) (1 + C suK7 * X ^ 2) := by
      simp [aC, aX]
    rw [this]; exact poly_alg_ne_zero_of_eval_zero_c2 (by simp)
  have hD_tau : 1 + aC suK7 * (aC suK7 * aX)⁻¹ ^ 2 =
      (1 + aC suK7 * aX ^ 2) / (aC suK7 * aX ^ 2) := by
    field_simp [hsu_ne, hX_ne]; ring
  have htauX : tauRat (algebraMap (Polynomial K7) (RatFunc K7) (C (-piK7) * X) /
      algebraMap (Polynomial K7) (RatFunc K7) (1 + C suK7 * X ^ 2)) =
      algebraMap (Polynomial K7) (RatFunc K7) (C (-piK7) * X) /
      algebraMap (Polynomial K7) (RatFunc K7) (1 + C suK7 * X ^ 2) := by
    simp only [map_div₀, map_mul, map_add, map_one, map_pow,
      show algebraMap (Polynomial K7) (RatFunc K7) (C (-piK7)) = aC (-piK7) from rfl,
      show algebraMap (Polynomial K7) (RatFunc K7) (C suK7) = aC suK7 from rfl,
      show algebraMap (Polynomial K7) (RatFunc K7) X = aX from rfl,
      tauRat_aC, tauRat_aX, hD_tau]
    field_simp [hsu_ne, hX_ne, hD_ne]
  have htauY : tauRat (algebraMap (Polynomial K7) (RatFunc K7) (1 - C suK7 * X ^ 2) /
      algebraMap (Polynomial K7) (RatFunc K7) (1 + C suK7 * X ^ 2) ^ 2) *
      (-(aC suK7 * aX ^ 2)⁻¹) =
      algebraMap (Polynomial K7) (RatFunc K7) (1 - C suK7 * X ^ 2) /
      algebraMap (Polynomial K7) (RatFunc K7) (1 + C suK7 * X ^ 2) ^ 2 := by
    simp only [map_div₀, map_sub, map_add, map_mul, map_one, map_pow,
      show algebraMap (Polynomial K7) (RatFunc K7) (C suK7) = aC suK7 from rfl,
      show algebraMap (Polynomial K7) (RatFunc K7) X = aX from rfl,
      tauRat_aC, tauRat_aX, hD_tau]
    field_simp [hsu_ne, hX_ne, hD_ne]
    ring
  apply Prod.ext
  · simp only [phiPt, tauQuadF_ofRat, htauX]
  · ext
    · simp only [phiPt, tauQuadF_c0, QuadF.mul_c0, QuadF.ofRat_c0, QuadF.ofRat_c1, QuadF.y_c0,
        QuadF.y_c1, mul_zero, zero_mul, add_zero, map_zero]
    · simp only [phiPt, tauQuadF_c1, QuadF.mul_c1, QuadF.ofRat_c0, QuadF.ofRat_c1, QuadF.y_c0,
        QuadF.y_c1, mul_one, zero_mul, add_zero]
      exact htauY

lemma sigmaQuadF_neg (P : QuadF × QuadF) :
    sigmaQuadF (-P.1, P.2) = (-(sigmaQuadF P).1, (sigmaQuadF P).2) := by
  apply Prod.ext <;> simp [sigmaQuadF, mul_neg]

/-- Algebraic identity: $\sigma(P) + \sigma(Q) = P + Q$ in `QuadF` (no curve equation needed!). -/
lemma eulerAddQuadF_sigma_both (P Q : QuadF × QuadF)
    (hP : P.1 ≠ 0) (hQ : Q.1 ≠ 0) (_hD : 1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2 ≠ 0) :
    eulerAddQuadF (sigmaQuadF P) (sigmaQuadF Q) = eulerAddQuadF P Q := by
  have hsu : suQuadF ≠ 0 := suQuadF_ne_zero
  have hu : uQuadF ≠ 0 := by rw [← suQuadF_sq]; exact pow_ne_zero 2 hsu
  have hsu2 : suQuadF ^ 2 = uQuadF := suQuadF_sq
  have h1 : 1 - uQuadF * (suQuadF * P.1)⁻¹ ^ 2 * (suQuadF * Q.1)⁻¹ ^ 2 =
      -(1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2) / (uQuadF * P.1 ^ 2 * Q.1 ^ 2) := by
    field_simp [hsu, hu, hP, hQ]; rw [← hsu2]; ring
  apply Prod.ext
  · simp only [eulerAddQuadF, sigmaQuadF, h1]
    field_simp [hsu, hu, hP, hQ, _hD]
    rw [← hsu2]; ring
  · simp only [eulerAddQuadF, sigmaQuadF, h1]
    field_simp [hsu, hu, hP, hQ, _hD]
    rw [← hsu2]; ring

/-- Algebraic identity: $\sigma(P) + Q = \sigma(P + Q)$ in `QuadF` for points on the Jacobi quartic! -/
lemma eulerAddQuadF_sigma_left (P Q : QuadF × QuadF)
    (hcP : P.2 ^ 2 = (1 - P.1 ^ 2) * (1 - uQuadF * P.1 ^ 2))
    (hcQ : Q.2 ^ 2 = (1 - Q.1 ^ 2) * (1 - uQuadF * Q.1 ^ 2))
    (hP : P.1 ≠ 0) (hPQ : P.1 ^ 2 ≠ Q.1 ^ 2)
    (hD : 1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2 ≠ 0)
    (hX3 : P.1 * Q.2 + Q.1 * P.2 ≠ 0) :
    eulerAddQuadF (sigmaQuadF P) Q = sigmaQuadF (eulerAddQuadF P Q) := by
  have hsu : suQuadF ≠ 0 := suQuadF_ne_zero
  have hsu2 : suQuadF ^ 2 = uQuadF := suQuadF_sq
  have hPQ_sub : P.1 ^ 2 - Q.1 ^ 2 ≠ 0 := sub_ne_zero.mpr hPQ
  have h1 : 1 - uQuadF * (suQuadF * P.1)⁻¹ ^ 2 * Q.1 ^ 2 = (P.1 ^ 2 - Q.1 ^ 2) / P.1 ^ 2 := by
    field_simp [hsu, hP]; rw [← hsu2]; ring
  have hcross : (P.1 * Q.2 - Q.1 * P.2) * (P.1 * Q.2 + Q.1 * P.2) =
      (P.1 ^ 2 - Q.1 ^ 2) * (1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2) := by
    calc (P.1 * Q.2 - Q.1 * P.2) * (P.1 * Q.2 + Q.1 * P.2)
        = P.1 ^ 2 * Q.2 ^ 2 - Q.1 ^ 2 * P.2 ^ 2 := by ring
      _ = P.1 ^ 2 * ((1 - Q.1 ^ 2) * (1 - uQuadF * Q.1 ^ 2)) -
            Q.1 ^ 2 * ((1 - P.1 ^ 2) * (1 - uQuadF * P.1 ^ 2)) := by rw [hcP, hcQ]
      _ = (P.1 ^ 2 - Q.1 ^ 2) * (1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2) := by ring
  apply Prod.ext
  · simp only [eulerAddQuadF, sigmaQuadF, h1]
    have hL : ((suQuadF * P.1)⁻¹ * Q.2 + Q.1 * (-P.2 / (suQuadF * P.1 ^ 2))) /
        ((P.1 ^ 2 - Q.1 ^ 2) / P.1 ^ 2) =
        (P.1 * Q.2 - Q.1 * P.2) / (suQuadF * (P.1 ^ 2 - Q.1 ^ 2)) := by
      field_simp [hsu, hP, hPQ_sub]; ring
    have hR : (suQuadF * ((P.1 * Q.2 + Q.1 * P.2) / (1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2)))⁻¹ =
        (1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2) / (suQuadF * (P.1 * Q.2 + Q.1 * P.2)) := by
      field_simp [hsu, hD, hX3]
    rw [hL, hR, div_eq_div_iff (mul_ne_zero hsu hPQ_sub) (mul_ne_zero hsu hX3)]
    linear_combination suQuadF * hcross
  · simp only [eulerAddQuadF, sigmaQuadF, h1]
    have hY_poly :
        (-(P.2 * Q.2 * (P.1 ^ 2 + Q.1 ^ 2) +
            P.1 * Q.1 * ((1 + uQuadF) * (P.1 ^ 2 + Q.1 ^ 2) - 2 * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2)))) *
          (P.1 * Q.2 + Q.1 * P.2) ^ 2 =
        -(P.2 * Q.2 * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2) -
          P.1 * Q.1 * ((1 + uQuadF) * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2) -
            2 * uQuadF * (P.1 ^ 2 + Q.1 ^ 2))) * (P.1 ^ 2 - Q.1 ^ 2) ^ 2 := by
      set A1 := P.1 ^ 2 + Q.1 ^ 2
      set B1 := (1 + uQuadF) * A1 - 2 * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2)
      set A2 := 1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2
      set B2 := (1 + uQuadF) * A2 - 2 * uQuadF * A1
      have hL0 : (-(P.2 * Q.2 * A1 + P.1 * Q.1 * B1)) * (P.1 * Q.2 + Q.1 * P.2) ^ 2 =
          (-P.1 * Q.1 * (2 * P.2 ^ 2 * Q.2 ^ 2 * A1 + B1 * (P.1 ^ 2 * Q.2 ^ 2 + Q.1 ^ 2 * P.2 ^ 2))) +
          (-(A1 * (P.1 ^ 2 * Q.2 ^ 2 + Q.1 ^ 2 * P.2 ^ 2) + 2 * P.1 ^ 2 * Q.1 ^ 2 * B1)) * (P.2 * Q.2) := by
        ring
      have hR0 : -(P.2 * Q.2 * A2 - P.1 * Q.1 * B2) * (P.1 ^ 2 - Q.1 ^ 2) ^ 2 =
          (P.1 * Q.1 * B2 * (P.1 ^ 2 - Q.1 ^ 2) ^ 2) +
          (-A2 * (P.1 ^ 2 - Q.1 ^ 2) ^ 2) * (P.2 * Q.2) := by
        ring
      rw [hL0, hR0, hcP, hcQ]
      simp only [A1, B1, A2, B2]; ring
    have hL : (-P.2 / (suQuadF * P.1 ^ 2) * Q.2 * (1 + uQuadF * (suQuadF * P.1)⁻¹ ^ 2 * Q.1 ^ 2) -
        (suQuadF * P.1)⁻¹ * Q.1 *
          ((1 + uQuadF) * (1 + uQuadF * (suQuadF * P.1)⁻¹ ^ 2 * Q.1 ^ 2) -
            2 * uQuadF * ((suQuadF * P.1)⁻¹ ^ 2 + Q.1 ^ 2))) /
        ((P.1 ^ 2 - Q.1 ^ 2) / P.1 ^ 2) ^ 2 =
        (-(P.2 * Q.2 * (P.1 ^ 2 + Q.1 ^ 2) +
            P.1 * Q.1 * ((1 + uQuadF) * (P.1 ^ 2 + Q.1 ^ 2) - 2 * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2)))) /
          (suQuadF * (P.1 ^ 2 - Q.1 ^ 2) ^ 2) := by
      field_simp [hsu, hP, hPQ_sub]; rw [← hsu2]; ring
    have hR : -((P.2 * Q.2 * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2) -
          P.1 * Q.1 * ((1 + uQuadF) * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2) -
            2 * uQuadF * (P.1 ^ 2 + Q.1 ^ 2))) / (1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2) ^ 2) /
        (suQuadF * ((P.1 * Q.2 + Q.1 * P.2) / (1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2)) ^ 2) =
        -(P.2 * Q.2 * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2) -
          P.1 * Q.1 * ((1 + uQuadF) * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2) -
            2 * uQuadF * (P.1 ^ 2 + Q.1 ^ 2))) /
          (suQuadF * (P.1 * Q.2 + Q.1 * P.2) ^ 2) := by
      field_simp [hsu, hD, hX3]
    rw [hL, hR, div_eq_div_iff (mul_ne_zero hsu (pow_ne_zero 2 hPQ_sub))
      (mul_ne_zero hsu (pow_ne_zero 2 hX3))]
    linear_combination suQuadF * hY_poly

/-- Helper: `1 - u * P.qX^2 * Q.qX^2 ≠ 0` for any two `Pt`s (since its PS has constantCoeff 1!). -/
lemma Pt.qD_ne_zero (P Q : Pt) : 1 - uQuadF * P.qX ^ 2 * Q.qX ^ 2 ≠ 0 := by
  intro h0
  have hps : MatchesQuadF (1 - uQuadF * P.qX ^ 2 * Q.qX ^ 2)
      (1 - PowerSeries.C uK7 * P.X ^ 2 * Q.X ^ 2) :=
    MatchesQuadF_sub MatchesQuadF_one
      (MatchesQuadF_mul (MatchesQuadF_mul MatchesQuadF_uQuadF (MatchesQuadF_pow P.hX_match 2))
        (MatchesQuadF_pow Q.hX_match 2))
  rw [h0] at hps
  have h1 : (1 - PowerSeries.C uK7 * P.X ^ 2 * Q.X ^ 2 : PowerSeries K7) = 0 :=
    MatchesPS_unique_ps (MatchesQuadF_pure hps rfl) MatchesPS_zero
  have hcc := congrArg PowerSeries.constantCoeff h1
  simp [P.hX0] at hcc

lemma Pt.qX_ne_zero_of_Lu_ne_zero {P : Pt} (h : PowerSeries.subst P.X Lu ≠ 0) : P.qX ≠ 0 := by
  intro h0
  have h1 : P.X = 0 := MatchesPS_unique_ps (MatchesQuadF_pure (h0 ▸ P.hX_match) rfl) MatchesPS_zero
  rw [h1, PowerSeries.subst_zero_of_constantCoeff_zero constantCoeff_Lu] at h
  exact h rfl

lemma Pt.qX_sq_ne_of_Lu_ne {P Q : Pt}
    (hpos : PowerSeries.subst P.X Lu ≠ PowerSeries.subst Q.X Lu)
    (hneg : PowerSeries.subst P.X Lu ≠ -PowerSeries.subst Q.X Lu) :
    P.qX ^ 2 ≠ Q.qX ^ 2 := by
  intro hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
  · have hX : P.X = Q.X := by
      have hm := P.hX_match
      rw [heq] at hm
      -- MatchesQuadF gives PS uniqueness too!
      have hd := MatchesQuadF_sub hm Q.hX_match
      rw [sub_self] at hd
      exact sub_eq_zero.mp (MatchesPS_unique_ps (MatchesQuadF_pure hd rfl) MatchesPS_zero)
    exact hpos (by rw [hX])
  · have hX : P.X = -Q.X := by
      have hm := P.hX_match
      rw [heq] at hm
      have hd := MatchesQuadF_sub hm (MatchesQuadF_neg Q.hX_match)
      rw [sub_self] at hd
      exact sub_eq_zero.mp (MatchesPS_unique_ps (MatchesQuadF_pure hd rfl) MatchesPS_zero)
    exact hneg (by rw [hX, subst_neg_Lu Q.hX0])

private lemma Lu_ne_zero : Lu ≠ 0 := by
  intro h0
  have h1 := congrArg (PowerSeries.coeff 1) h0
  simp [Lu, Acoeff_zero] at h1

private lemma C_mul_Lu_ne_zero {c : K7} (hc : c ≠ 0) : PowerSeries.C c * Lu ≠ 0 := by
  intro h0
  have h1 := congrArg (PowerSeries.coeff 1) h0
  simp [PowerSeries.coeff_C_mul, Lu, Acoeff_zero] at h1
  exact hc h1

/-- $\tau$ fixes every multiple $b \cdot P_{-\pi}$ for all $b \in \mathbb{Z}$. -/
lemma tauQuadF_zsmulPt_phiPt (b : ℤ) :
    (tauQuadF (zsmulPt b phiPt).qX, tauQuadF (zsmulPt b phiPt).qY) =
      ((zsmulPt b phiPt).qX, (zsmulPt b phiPt).qY) := by
  have hnat : ∀ n : ℕ,
      (tauQuadF (nsmulPt n phiPt).qX, tauQuadF (nsmulPt n phiPt).qY) =
        ((nsmulPt n phiPt).qX, (nsmulPt n phiPt).qY) := by
    intro n
    induction n with
    | zero => ext <;> simp [nsmulPt, zeroPt]
    | succ n ih =>
      change (tauQuadF (addPt (nsmulPt n phiPt) phiPt).qX,
        tauQuadF (addPt (nsmulPt n phiPt) phiPt).qY) =
        ((addPt (nsmulPt n phiPt) phiPt).qX, (addPt (nsmulPt n phiPt) phiPt).qY)
      rw [addPt_qX, addPt_qY, tauQuadF_eulerAddQuadF, ih, tauQuadF_phiPt]
  cases b with
  | ofNat n => exact hnat n
  | negSucc n =>
    change (tauQuadF (-(nsmulPt (n + 1) phiPt).qX), tauQuadF (nsmulPt (n + 1) phiPt).qY) =
      (-(nsmulPt (n + 1) phiPt).qX, (nsmulPt (n + 1) phiPt).qY)
    have h := hnat (n + 1)
    apply Prod.ext
    · dsimp only; rw [map_neg]; exact congrArg (fun p => -p.1) h
    · dsimp only; exact congrArg Prod.snd h

/-- $\tau$ sends $a \cdot P_1$ to $a \cdot P_1$ (if $a$ even) or $\sigma(a \cdot P_1)$ (if $a$ odd). -/
lemma tauQuadF_zsmulPt_onePt (a : ℤ) :
    (tauQuadF (zsmulPt a onePt).qX, tauQuadF (zsmulPt a onePt).qY) =
      if a % 2 = 0 then ((zsmulPt a onePt).qX, (zsmulPt a onePt).qY)
      else sigmaQuadF ((zsmulPt a onePt).qX, (zsmulPt a onePt).qY) := by
  have hone_ne : onePt.qX ≠ 0 :=
    Pt.qX_ne_zero_of_Lu_ne_zero (by rw [subst_Lu_onePt]; exact Lu_ne_zero)
  have hnat : ∀ n : ℕ,
      (tauQuadF (nsmulPt n onePt).qX, tauQuadF (nsmulPt n onePt).qY) =
        if n % 2 = 0 then ((nsmulPt n onePt).qX, (nsmulPt n onePt).qY)
        else sigmaQuadF ((nsmulPt n onePt).qX, (nsmulPt n onePt).qY) := by
    intro n
    induction n with
    | zero => ext <;> simp [nsmulPt, zeroPt]
    | succ n ih =>
      change (tauQuadF (addPt (nsmulPt n onePt) onePt).qX,
        tauQuadF (addPt (nsmulPt n onePt) onePt).qY) =
        if (n + 1) % 2 = 0 then ((addPt (nsmulPt n onePt) onePt).qX, (addPt (nsmulPt n onePt) onePt).qY)
        else sigmaQuadF ((addPt (nsmulPt n onePt) onePt).qX, (addPt (nsmulPt n onePt) onePt).qY)
      rw [addPt_qX, addPt_qY, tauQuadF_eulerAddQuadF, ih, tauQuadF_onePt]
      by_cases hn : n % 2 = 0
      · have hn1 : (n + 1) % 2 ≠ 0 := by omega
        rw [if_pos hn, if_neg hn1]
        have hPQ : onePt.qX ^ 2 ≠ (nsmulPt n onePt).qX ^ 2 := by
          apply Pt.qX_sq_ne_of_Lu_ne
          · rw [subst_Lu_onePt, subst_Lu_nsmulPt, subst_Lu_onePt]
            intro heq
            have h0 : PowerSeries.C ((1 : K7) - (n : K7)) * Lu = 0 := by
              rw [map_sub, map_one]; linear_combination heq
            have hne : (1 : K7) - (n : K7) ≠ 0 := by
              intro h1
              have h2 : (1 : ℕ) = n := Nat.cast_injective (sub_eq_zero.mp h1)
              omega
            exact C_mul_Lu_ne_zero hne h0
          · rw [subst_Lu_onePt, subst_Lu_nsmulPt, subst_Lu_onePt]
            intro heq
            have h0 : PowerSeries.C (((n + 1 : ℕ) : K7)) * Lu = 0 := by
              rw [Nat.cast_add, Nat.cast_one, map_add, map_one]; linear_combination heq
            exact C_mul_Lu_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) h0
        have hX3 : onePt.qX * (nsmulPt n onePt).qY + (nsmulPt n onePt).qX * onePt.qY ≠ 0 := by
          have hadd_ne : (addPt onePt (nsmulPt n onePt)).qX ≠ 0 := by
            apply Pt.qX_ne_zero_of_Lu_ne_zero
            rw [subst_Lu_addPt, subst_Lu_onePt, subst_Lu_nsmulPt, subst_Lu_onePt]
            have heq : Lu + PowerSeries.C (n : K7) * Lu = PowerSeries.C ((n + 1 : ℕ) : K7) * Lu := by
              rw [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
            rw [heq]
            exact C_mul_Lu_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
          intro h0
          apply hadd_ne
          change (onePt.qX * (nsmulPt n onePt).qY + (nsmulPt n onePt).qX * onePt.qY) / _ = 0
          rw [h0, zero_div]
        rw [eulerAddQuadF_comm,
          eulerAddQuadF_sigma_left (onePt.qX, onePt.qY) ((nsmulPt n onePt).qX, (nsmulPt n onePt).qY)
            onePt.qcurve (nsmulPt n onePt).qcurve hone_ne hPQ (Pt.qD_ne_zero onePt (nsmulPt n onePt)) hX3,
          eulerAddQuadF_comm]
      · have hn1 : (n + 1) % 2 = 0 := by omega
        rw [if_neg hn, if_pos hn1]
        have hn_ne : (nsmulPt n onePt).qX ≠ 0 := by
          apply Pt.qX_ne_zero_of_Lu_ne_zero
          rw [subst_Lu_nsmulPt, subst_Lu_onePt]
          exact C_mul_Lu_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        exact eulerAddQuadF_sigma_both ((nsmulPt n onePt).qX, (nsmulPt n onePt).qY)
          (onePt.qX, onePt.qY) hn_ne hone_ne (Pt.qD_ne_zero (nsmulPt n onePt) onePt)
  cases a with
  | ofNat n =>
    have hmod : (Int.ofNat n % 2 = 0) ↔ (n % 2 = 0) := by
      change (n : ℤ) % 2 = 0 ↔ n % 2 = 0; omega
    simpa only [zsmulPt, hmod] using hnat n
  | negSucc n =>
    have hmod : ((Int.negSucc n) % 2 = 0) ↔ ((n + 1) % 2 = 0) := by
      rw [Int.negSucc_eq]; omega
    have h := hnat (n + 1)
    change (tauQuadF (-(nsmulPt (n + 1) onePt).qX), tauQuadF (nsmulPt (n + 1) onePt).qY) =
      if Int.negSucc n % 2 = 0 then (-(nsmulPt (n + 1) onePt).qX, (nsmulPt (n + 1) onePt).qY)
      else sigmaQuadF (-(nsmulPt (n + 1) onePt).qX, (nsmulPt (n + 1) onePt).qY)
    simp only [hmod]
    by_cases hn : (n + 1) % 2 = 0
    · rw [if_pos hn] at h ⊢
      apply Prod.ext
      · dsimp only; rw [map_neg]; exact congrArg (fun p => -p.1) h
      · dsimp only; exact congrArg Prod.snd h
    · rw [if_neg hn] at h ⊢
      rw [sigmaQuadF_neg ((nsmulPt (n + 1) onePt).qX, (nsmulPt (n + 1) onePt).qY)]
      apply Prod.ext
      · dsimp only; rw [map_neg]; exact congrArg (fun p => -p.1) h
      · dsimp only; exact congrArg Prod.snd h

private lemma int_sub_mul_piK7_ne_zero {a b : ℤ} (ha : a % 2 ≠ 0) :
    (a : K7) - (b : K7) * piK7 ≠ 0 := by
  intro h0
  have him := congrArg QuadNeg7.im h0
  simp only [QuadNeg7.sub_im, QuadNeg7.intCast_im, QuadNeg7.mul_im, QuadNeg7.intCast_re,
    QuadNeg7.zero_im, piK7, zero_mul, add_zero, zero_sub, neg_eq_zero] at him
  have hb0 : b = 0 := by
    have : (b : ℚ) = 0 := by linarith
    exact Int.cast_eq_zero.mp this
  subst hb0
  have hre := congrArg QuadNeg7.re h0
  simp only [Int.cast_zero, zero_mul, sub_zero, QuadNeg7.intCast_re, QuadNeg7.zero_re] at hre
  have ha0 : a = 0 := Int.cast_eq_zero.mp hre
  omega

/-- For odd $a$ and even $b$, the rational $X$-coordinate $r = X(\mathrm{pt}(a, b)) \in K_7(X)$
satisfies $\tau(r) = 1 / (\sqrt{u} \cdot r)$. -/
lemma tauRat_pt_of_odd_even {a b : ℤ} (ha : a % 2 ≠ 0) (hb : b % 2 = 0) :
    tauRat (pt a b).qX.c0 = (aC suK7 * (pt a b).qX.c0)⁻¹ := by
  set P := zsmulPt a onePt
  set Q := zsmulPt b phiPt
  have htauP := tauQuadF_zsmulPt_onePt a
  rw [if_neg ha] at htauP
  have htauQ := tauQuadF_zsmulPt_phiPt b
  have hP_ne : P.qX ≠ 0 := by
    apply Pt.qX_ne_zero_of_Lu_ne_zero
    rw [subst_Lu_zsmulPt, subst_Lu_onePt]
    exact C_mul_Lu_ne_zero (Int.cast_ne_zero.mpr (by omega))
  have hPQ : P.qX ^ 2 ≠ Q.qX ^ 2 := by
    apply Pt.qX_sq_ne_of_Lu_ne
    · rw [subst_Lu_zsmulPt, subst_Lu_onePt, subst_Lu_zsmulPt, subst_Lu_phiPt]
      intro heq
      have h0 : PowerSeries.C ((a : K7) - (-b : ℤ) * piK7) * Lu = 0 := by
        simp only [Int.cast_neg, neg_mul, sub_neg_eq_add, map_add, map_mul, map_neg] at heq ⊢
        linear_combination heq
      exact C_mul_Lu_ne_zero (int_sub_mul_piK7_ne_zero ha) h0
    · rw [subst_Lu_zsmulPt, subst_Lu_onePt, subst_Lu_zsmulPt, subst_Lu_phiPt]
      intro heq
      have h0 : PowerSeries.C ((a : K7) - (b : K7) * piK7) * Lu = 0 := by
        simp only [map_sub, map_mul, map_neg] at heq ⊢
        linear_combination heq
      exact C_mul_Lu_ne_zero (int_sub_mul_piK7_ne_zero ha) h0
  have hX3 : P.qX * Q.qY + Q.qX * P.qY ≠ 0 := by
    have hpt_ne : (pt a b).qX ≠ 0 := by
      apply Pt.qX_ne_zero_of_Lu_ne_zero
      rw [subst_Lu_pt]
      exact C_mul_Lu_ne_zero (int_sub_mul_piK7_ne_zero ha)
    intro h0
    apply hpt_ne
    change (P.qX * Q.qY + Q.qX * P.qY) / _ = 0
    rw [h0, zero_div]
  have htau_pt : (tauQuadF (pt a b).qX, tauQuadF (pt a b).qY) =
      sigmaQuadF ((pt a b).qX, (pt a b).qY) := by
    change (tauQuadF (addPt P Q).qX, tauQuadF (addPt P Q).qY) =
      sigmaQuadF ((addPt P Q).qX, (addPt P Q).qY)
    rw [addPt_qX, addPt_qY, tauQuadF_eulerAddQuadF, htauP, htauQ]
    exact eulerAddQuadF_sigma_left (P.qX, P.qY) (Q.qX, Q.qY) P.qcurve Q.qcurve
      hP_ne hPQ (Pt.qD_ne_zero P Q) hX3
  have hXeq : tauQuadF (pt a b).qX = (suQuadF * (pt a b).qX)⁻¹ :=
    congrArg Prod.fst htau_pt
  have hc1 : (pt a b).qX.c1 = 0 := pt_qX_c1_eq_zero_of_odd_add (by omega)
  have hqX : (pt a b).qX = QuadF.ofRat (pt a b).qX.c0 := by ext <;> simp [hc1]
  rw [hqX, tauQuadF_ofRat, suQuadF, ← map_mul, QuadF.inv_ofRat] at hXeq
  exact congrArg QuadF.c0 hXeq

/-- Helper: sign-flip automorphism `f(x) ↦ f(-x)` on `PowerSeries K7`. -/
noncomputable def negX_ps (f : PowerSeries K7) : PowerSeries K7 :=
  PowerSeries.mk fun n => (-1 : K7) ^ n * PowerSeries.coeff n f

private lemma negX_ps_mul (f g : PowerSeries K7) :
    negX_ps (f * g) = negX_ps f * negX_ps g := by
  apply PowerSeries.ext
  intro n
  simp only [negX_ps, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro ab hab
  have hsum := Finset.mem_antidiagonal.mp hab
  rw [← hsum, pow_add]; ring

private lemma negX_ps_of_odd {f : PowerSeries K7} (hf : isOddPS f) : negX_ps f = -f := by
  apply PowerSeries.ext
  intro n
  simp only [negX_ps, PowerSeries.coeff_mk, map_neg]
  by_cases hn : n % 2 = 0
  · rw [hf n hn, mul_zero, neg_zero]
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), neg_one_mul]

private lemma negX_ps_poly (Q : Polynomial K7) :
    negX_ps (Q : PowerSeries K7) = ((Q.comp (-X) : Polynomial K7) : PowerSeries K7) := by
  apply PowerSeries.ext
  intro n
  simp only [negX_ps, PowerSeries.coeff_mk, Polynomial.coeff_coe]
  induction Q using Polynomial.induction_on' with
  | add P R ihP ihR =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, mul_add, ihP, ihR]
  | monomial k c =>
    rw [Polynomial.monomial_comp]
    have hpow : (-X : Polynomial K7) ^ k = C ((-1 : K7) ^ k) * X ^ k := by
      rw [show (-X : Polynomial K7) = C (-1 : K7) * X by simp, mul_pow, ← map_pow]
    rw [hpow, ← mul_assoc, ← map_mul, Polynomial.coeff_monomial, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hkn : n = k
    · subst hkn; simp [mul_comm]
    · simp [hkn, Ne.symm hkn]

/-- **Structural theorem for the $\bar{\varpi}$-isogeny rational function $X_{\bar{\varpi}} = N / D$:**
for an odd prime $p = x^2 + 7 y^2$, $a = x + y$, $b = 2y$, the coprime fraction $N / D$
satisfies $\deg N = p$, $\deg D \le p - 1$, $D(0) \neq 0$, $D \cdot g = N$,
$N_p = \pm (\sqrt{u})^h D_0$, and $D_j = (D_0 / N_p) (\sqrt{u})^j N_{p - j}$ for all $j \le p$. -/
lemma pt_wbar_poly_structure (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ)) :
    let h := p / 2
    let a := x + y
    let b := 2 * y
    let r := (pt a b).qX.c0
    let N := r.num
    let D := r.denom
    D.eval 0 ≠ 0 ∧
    (D : PowerSeries K7) * (pt a b).X = (N : PowerSeries K7) ∧
    N.natDegree = p ∧
    D.natDegree ≤ p - 1 ∧
    (N.coeff p = suK7 ^ h * D.coeff 0 ∨ N.coeff p = -(suK7 ^ h * D.coeff 0)) ∧
    ∀ j ≤ p, D.coeff j = (D.coeff 0 / N.coeff p) * suK7 ^ j * N.coeff (p - j) := by
  intro h a b r N D
  have hp : p.Prime := Fact.out
  have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * h + 1 = p := by omega
  have ha_odd : a % 2 ≠ 0 := by
    have hsq : a ^ 2 = (p : ℤ) + 2 * (x * y - 3 * y ^ 2) := by
      simp only [a]; linear_combination hxy
    intro hev
    have h2dvd : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero hev
    obtain ⟨k, hk⟩ := h2dvd
    have hp_ev : (p : ℤ) % 2 = 0 := by
      have : (p : ℤ) = 2 * (2 * k ^ 2 - (x * y - 3 * y ^ 2)) := by
        rw [hk] at hsq; linear_combination -hsq
      omega
    omega
  have hb_even : b % 2 = 0 := by simp only [b]; omega
  have hab_odd : (a + b) % 2 ≠ 0 := by omega
  have hc1 : (pt a b).qX.c1 = 0 := pt_qX_c1_eq_zero_of_odd_add hab_odd
  have hr_match : MatchesPS r (pt a b).X := MatchesQuadF_pure (pt a b).hX_match hc1
  obtain ⟨hD0, hDg⟩ := MatchesPS_num_denom hr_match
  have hcop : IsCoprime N D := r.isCoprime_num_denom
  have hD_ne : D ≠ 0 := r.denom_ne_zero
  -- Step 1: max (deg N) (deg D) = p via rfHeight_pt_exact!
  have hmax_deg : max N.natDegree D.natDegree = p := by
    have hsq_eq : (pt a b).sqRat = algebraMap (Polynomial K7) (RatFunc K7) (N ^ 2) /
        algebraMap (Polynomial K7) (RatFunc K7) (D ^ 2) := by
      have h1 : (pt a b).sqRat = r ^ 2 := by
        simp only [Pt.sqRat, r, sq, QuadF.mul_c0, hc1, mul_zero, add_zero]
      rw [h1, ← RatFunc.num_div_denom r, div_pow, map_pow, map_pow]
    have hcop2 : IsCoprime (N ^ 2) (D ^ 2) := (hcop.pow_left).pow_right
    have hh1 : rfHeight (pt a b).sqRat = max (N ^ 2).natDegree (D ^ 2).natDegree := by
      rw [hsq_eq, rfHeight_div_of_isCoprime (pow_ne_zero 2 hD_ne) hcop2]
    have hdegN2 : (N ^ 2).natDegree = 2 * N.natDegree := Polynomial.natDegree_pow N 2
    have hdegD2 : (D ^ 2).natDegree = 2 * D.natDegree := Polynomial.natDegree_pow D 2
    have hnorm : a ^ 2 - a * b + 2 * b ^ 2 = (p : ℤ) := by
      simp only [a, b]; linear_combination hxy
    have hh2 := rfHeight_pt_exact a b
    rw [hnorm, hh1, hdegN2, hdegD2] at hh2
    omega
  -- Step 2: D is even and N is odd => D.natDegree ≠ p => deg N = p, deg D ≤ p - 1!
  have hND_par : D.comp (-X) = D ∧ N.comp (-X) = -N := by
    have hflip := congrArg negX_ps hDg
    rw [negX_ps_mul, negX_ps_of_odd (pt a b).hX_odd, negX_ps_poly, negX_ps_poly] at hflip
    have hcross_ps : ((D.comp (-X) * (-N) : Polynomial K7) : PowerSeries K7) =
        ((N.comp (-X) * D : Polynomial K7) : PowerSeries K7) := by
      simp only [Polynomial.coe_mul, Polynomial.coe_neg]
      calc (D.comp (-X) : PowerSeries K7) * -(N : PowerSeries K7)
          = (D.comp (-X) : PowerSeries K7) * -((D : PowerSeries K7) * (pt a b).X) := by rw [← hDg]
        _ = ((D.comp (-X) : PowerSeries K7) * -(pt a b).X) * (D : PowerSeries K7) := by ring
        _ = (N.comp (-X) : PowerSeries K7) * (D : PowerSeries K7) := by rw [hflip]
    have hcross : D.comp (-X) * (-N) = N.comp (-X) * D := Polynomial.coe_injective K7 hcross_ps
    have hD_dvd_Dm : D ∣ D.comp (-X) := by
      have hdvd : D ∣ (-N) * D.comp (-X) := ⟨N.comp (-X), by linear_combination hcross⟩
      exact (hcop.symm.neg_right).dvd_of_dvd_mul_left hdvd
    have hDm_deg : (D.comp (-X)).natDegree = D.natDegree := by
      have h1 : (D.comp (-X)).natDegree ≤ D.natDegree := by
        simpa using Polynomial.natDegree_comp_le (p := D) (q := -X)
      have h2 : D.natDegree ≤ (D.comp (-X)).natDegree := by
        have hcomp : (D.comp (-X)).comp (-X) = D := by
          rw [Polynomial.comp_assoc]; simp
        conv_lhs => rw [← hcomp]
        simpa using Polynomial.natDegree_comp_le (p := D.comp (-X)) (q := -X)
      omega
    obtain ⟨Q, hQ⟩ := hD_dvd_Dm
    have hQ_ne : Q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hQ
      have := congrArg (Polynomial.eval 0) hQ
      simp [Polynomial.eval_comp] at this
      exact hD0 this
    have hQ_deg : Q.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hQ
      rw [hDm_deg, Polynomial.natDegree_mul hD_ne hQ_ne] at hdeg
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg] at hQ
    have hQ0 : Q.coeff 0 = 1 := by
      have hev := congrArg (Polynomial.eval 0) hQ
      simp only [Polynomial.eval_comp, eval_neg, eval_X, neg_zero, eval_mul, eval_C] at hev
      exact mul_left_cancel₀ hD0 (by linear_combination -hev)
    rw [hQ0, map_one, mul_one] at hQ
    refine ⟨hQ, ?_⟩
    have hN_eq : D * (N.comp (-X) + N) = 0 := by
      rw [hQ] at hcross; linear_combination -hcross
    have hN_sum : N.comp (-X) + N = 0 := (mul_eq_zero.mp hN_eq).resolve_left hD_ne
    exact eq_neg_of_add_eq_zero_left hN_sum
  have hD_odd_zero : ∀ k, k % 2 = 1 → D.coeff k = 0 := by
    intro k hk
    have h := congrArg (fun Q : Polynomial K7 => Q.coeff k) hND_par.1
    have hc : (D.comp (-X)).coeff k = (-1 : K7) ^ k * D.coeff k := by
      have hps := congrArg (PowerSeries.coeff k) (negX_ps_poly D)
      simpa [negX_ps] using hps.symm
    rw [hc, Odd.neg_one_pow (Nat.odd_iff.mpr hk), neg_one_mul] at h
    have h2 : (2 : K7) * D.coeff k = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero_K7
  have hD_deg_ne_p : D.natDegree ≠ p := by
    intro hDp
    have hlc : D.coeff p ≠ 0 := by rw [← hDp]; exact Polynomial.leadingCoeff_ne_zero.mpr hD_ne
    exact hlc (hD_odd_zero p hodd_p)
  have hN_deg : N.natDegree = p := by omega
  have hD_deg : D.natDegree ≤ p - 1 := by omega
  -- Step 3: Reciprocal identity via tauRat_pt_of_odd_even!
  have htau := tauRat_pt_of_odd_even ha_odd hb_even
  have haD_ne : algebraMap (Polynomial K7) (RatFunc K7) D ≠ 0 := poly_alg_ne_zero_of_eval_zero_c2 hD0
  have hN_ne : N ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hN_deg; exact hp.ne_zero hN_deg.symm
  have haN_ne : algebraMap (Polynomial K7) (RatFunc K7) N ≠ 0 := by
    intro h0; exact hN_ne (RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm))
  have hsuX_ne : (aC suK7 * aX) ^ p ≠ 0 :=
    pow_ne_zero p (mul_ne_zero (aC_ne_zero suK7_ne_zero) aX_ne_zero)
  have hrevD_ne : revSu p D ≠ 0 := by
    intro h0
    have hc := congrArg (fun Q : Polynomial K7 => Q.coeff p) h0
    rw [coeff_revSu, if_pos (le_refl p), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_zero] at hc
    exact mul_ne_zero hD0 (pow_ne_zero p suK7_ne_zero) hc
  have harevD_ne : algebraMap (Polynomial K7) (RatFunc K7) (revSu p D) ≠ 0 := by
    intro h0; exact hrevD_ne (RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm))
  have hcross_rev : C suK7 * N * revSu p N = D * revSu p D := by
    apply RatFunc.algebraMap_injective K7
    simp only [map_mul]
    have hr_nd : r = algebraMap (Polynomial K7) (RatFunc K7) N /
        algebraMap (Polynomial K7) (RatFunc K7) D := (RatFunc.num_div_denom r).symm
    change tauRat r = (aC suK7 * r)⁻¹ at htau
    rw [hr_nd, map_div₀, tauRat_algebraMap, tauRat_algebraMap] at htau
    have htau_rev : evalTauPoly N / evalTauPoly D =
        algebraMap (Polynomial K7) (RatFunc K7) (revSu p N) /
        algebraMap (Polynomial K7) (RatFunc K7) (revSu p D) := by
      rw [← mul_evalTauPoly_eq_revSu p N (le_of_eq hN_deg),
          ← mul_evalTauPoly_eq_revSu p D (by omega)]
      rw [mul_div_mul_left _ _ hsuX_ne]
    rw [htau_rev, mul_div_assoc', inv_div] at htau
    have hsuN_ne : aC suK7 * algebraMap (Polynomial K7) (RatFunc K7) N ≠ 0 :=
      mul_ne_zero (aC_ne_zero suK7_ne_zero) haN_ne
    have h1 := (div_eq_div_iff harevD_ne hsuN_ne).mp htau
    change algebraMap (Polynomial K7) (RatFunc K7) (revSu p N) *
        (algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
          algebraMap (Polynomial K7) (RatFunc K7) N) =
      algebraMap (Polynomial K7) (RatFunc K7) D *
        algebraMap (Polynomial K7) (RatFunc K7) (revSu p D) at h1
    linear_combination h1
  have hN_dvd_revD : N ∣ revSu p D := by
    have hdvd : N ∣ D * revSu p D := ⟨C suK7 * revSu p N, by linear_combination -hcross_rev⟩
    exact hcop.dvd_of_dvd_mul_left hdvd
  obtain ⟨Q, hQ⟩ := hN_dvd_revD
  have hrevD_deg : (revSu p D).natDegree = p := by
    apply le_antisymm (natDegree_revSu_le p D)
    apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_revSu, if_pos (le_refl p), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
    exact mul_ne_zero hD0 (pow_ne_zero p suK7_ne_zero)
  have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact hrevD_ne hQ
  have hQ_deg : Q.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hQ
    rw [hrevD_deg, Polynomial.natDegree_mul hN_ne hQ_ne, hN_deg] at hd
    omega
  set lam : K7 := Q.coeff 0
  have hQ_C : Q = C lam := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
  rw [hQ_C, mul_comm] at hQ
  have hrevN_eq : C suK7 * revSu p N = C lam * D := by
    apply mul_left_cancel₀ hN_ne
    calc N * (C suK7 * revSu p N) = C suK7 * N * revSu p N := by ring
      _ = D * revSu p D := hcross_rev
      _ = D * (C lam * N) := by rw [hQ]
      _ = N * (C lam * D) := by ring
  have hrel_p : D.coeff 0 * suK7 ^ p = lam * N.coeff p := by
    have hc := congrArg (fun P : Polynomial K7 => P.coeff p) hQ
    rw [coeff_revSu, if_pos (le_refl p), Nat.sub_self, Polynomial.coeff_C_mul] at hc
    exact hc
  have hrel_0 : suK7 * N.coeff p = lam * D.coeff 0 := by
    have hc := congrArg (fun P : Polynomial K7 => P.coeff 0) hrevN_eq
    rw [Polynomial.coeff_C_mul, coeff_revSu, if_pos (Nat.zero_le p), Nat.sub_zero, pow_zero,
      mul_one, Polynomial.coeff_C_mul] at hc
    exact hc
  have hD0_c : D.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hNp_ne : N.coeff p ≠ 0 := by rw [← hN_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hN_ne
  have hNp_sq : (N.coeff p) ^ 2 = (suK7 ^ h * D.coeff 0) ^ 2 := by
    have hlam_eq : suK7 * (N.coeff p) ^ 2 = suK7 ^ p * (D.coeff 0) ^ 2 := by
      calc suK7 * (N.coeff p) ^ 2 = (suK7 * N.coeff p) * N.coeff p := by ring
        _ = (lam * D.coeff 0) * N.coeff p := by rw [hrel_0]
        _ = (lam * N.coeff p) * D.coeff 0 := by ring
        _ = (D.coeff 0 * suK7 ^ p) * D.coeff 0 := by rw [← hrel_p]
        _ = suK7 ^ p * (D.coeff 0) ^ 2 := by ring
    have hp_pow : suK7 ^ p = suK7 * (suK7 ^ h) ^ 2 := by
      rw [← h2h, pow_add, pow_one, mul_comm 2 h, pow_mul, mul_comm]
    rw [hp_pow] at hlam_eq
    apply mul_left_cancel₀ suK7_ne_zero
    linear_combination hlam_eq
  have hNp_sign : N.coeff p = suK7 ^ h * D.coeff 0 ∨ N.coeff p = -(suK7 ^ h * D.coeff 0) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hNp_sq
  have hDj : ∀ j ≤ p, D.coeff j = (D.coeff 0 / N.coeff p) * suK7 ^ j * N.coeff (p - j) := by
    intro j hj
    have hc := congrArg (fun P : Polynomial K7 => P.coeff j) hrevN_eq
    rw [Polynomial.coeff_C_mul, coeff_revSu, if_pos hj, Polynomial.coeff_C_mul] at hc
    have hlam : lam = suK7 * N.coeff p / D.coeff 0 := by
      rw [eq_div_iff hD0_c]; exact hrel_0.symm
    rw [hlam] at hc
    have hsuNp : suK7 * N.coeff p ≠ 0 := mul_ne_zero suK7_ne_zero hNp_ne
    apply mul_left_cancel₀ hsuNp
    field_simp [hD0_c, hNp_ne] at hc ⊢
    linear_combination -hc
  exact ⟨hD0, hDg, hN_deg, hD_deg, hNp_sign, hDj⟩

/-! ### Part C4: Primitive scaling, mod $p$, mod $p^2$ climax, and main theorem -/

def piBarO7 : O7 := ⟨1, -1⟩

private lemma suK7_mul_piBar_sq : suK7 * O7.toK7 (piBarO7 ^ 2) = 1 := by
  have h1 : piBarO7 ^ 2 = ⟨-1, -1⟩ := by
    ext <;> simp [sq, piBarO7]
  rw [h1]
  ext <;> simp [suK7, O7.toK7] <;> norm_num

private lemma isPInt_suK7_zpow (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0) (k : ℤ) :
    isPInt x y (suK7 ^ k) := by
  have hsu : isPInt x y suK7 := isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod isHalfO7_suK7
  have hsu_inv : suK7⁻¹ = O7.toK7 (piBarO7 ^ 2) := by
    apply mul_left_cancel₀ suK7_ne_zero
    rw [mul_inv_cancel₀ suK7_ne_zero, suK7_mul_piBar_sq]
  cases k with
  | ofNat n =>
    change isPInt x y (suK7 ^ (n : ℤ))
    rw [zpow_natCast]
    exact isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod hsu n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, hsu_inv]
    exact isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod (isPInt_of_O7 x y p hxy (piBarO7 ^ 2)) (n + 1)

private lemma isPInt_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {ι : Type*} (s : Finset ι) (f : ι → K7) (hf : ∀ i ∈ s, isPInt x y (f i)) :
    isPInt x y (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPInt_zero x y p hxy
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPInt_add p hp2 r2 hr2 x y hxy hwbar_mod
      (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma toZMod2_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {ι : Type*} (s : Finset ι) (f : ι → K7)
    (hf : ∀ i, isPInt x y (f i)) (hsum : isPInt x y (∑ i ∈ s, f i)) :
    toZMod2 p hp2 r2 hr2 x y (∑ i ∈ s, f i) hsum =
      ∑ i ∈ s, toZMod2 p hp2 r2 hr2 x y (f i) (hf i) := by
  classical
  revert hsum
  induction s using Finset.induction_on with
  | empty =>
    intro hsum
    have h0 : toZMod2 p hp2 r2 hr2 x y (O7.toK7 0) (isPInt_of_O7 x y p hxy 0) = 0 := by
      rw [toZMod2_of_O7 p hp2 r2 hr2 x y hxy hwbar_mod 0]; simp
    simp only [Finset.sum_empty] at hsum ⊢
    convert h0 using 1
    simp
  | insert a s ha ih =>
    intro hsum
    have hrest : isPInt x y (∑ i ∈ s, f i) :=
      isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod s f (fun i _ => hf i)
    have hadd : isPInt x y (f a + ∑ i ∈ s, f i) :=
      isPInt_add p hp2 r2 hr2 x y hxy hwbar_mod (hf a) hrest
    have h1 : toZMod2 p hp2 r2 hr2 x y (∑ i ∈ insert a s, f i) hsum =
        toZMod2 p hp2 r2 hr2 x y (f a + ∑ i ∈ s, f i) hadd := by
      congr 1; exact Finset.sum_insert ha
    rw [h1, toZMod2_add p hp2 r2 hr2 x y hxy hwbar_mod (hf a) hrest hadd,
      ih hrest, Finset.sum_insert ha]

private lemma wbar_toK7_ne_zero (p : ℕ) [Fact p.Prime] (x y : ℤ)
    (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ)) : O7.toK7 (wbar x y) ≠ 0 := by
  intro h0
  have h1 := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm)
  have hn := wbar_norm p x y hxy
  rw [h1, (O7.norm_eq_zero_iff 0).mpr rfl] at hn
  exact (Fact.out : p.Prime).ne_zero hn.symm

private lemma coeff_pow_diag {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) (d : ℕ) :
    PowerSeries.coeff d (g ^ d) = (PowerSeries.coeff 1 g) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', PowerSeries.coeff_mul, pow_succ']
    rw [Finset.sum_eq_single (1, d)]
    · rw [ih]
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      rcases lt_trichotomy ab.1 1 with hlt | heq | hgt
      · have ha0 : ab.1 = 0 := by omega
        rw [ha0, PowerSeries.coeff_zero_eq_constantCoeff, hg0, zero_mul]
      · exfalso; apply hne; ext <;> dsimp <;> omega
      · have hbd : ab.2 < d := by omega
        rw [coeff_pow_eq_zero_of_lt hg0 d ab.2 hbd, mul_zero]
    · intro hm; exfalso; exact hm (Finset.mem_antidiagonal.mpr (by omega))

/-- Ring homomorphism `QuadNeg7 (ZMod (p^2)) →+* ZMod (p^2)` sending `⟨a, b⟩ ↦ a + b * r2`. -/
def phiR2 (p : ℕ) (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) :
    QuadNeg7 (ZMod (p ^ 2)) →+* ZMod (p ^ 2) where
  toFun z := z.re + z.im * r2
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp only [QuadNeg7.mul_re, QuadNeg7.mul_im]
    linear_combination -(a.im * b.im) * hr2

private lemma toZMod2_congr (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ)
    {z1 z2 : K7} (h1 : isPInt x y z1) (h2 : isPInt x y z2) (heq : z1 = z2) :
    toZMod2 p hp2 r2 hr2 x y z1 h1 = toZMod2 p hp2 r2 hr2 x y z2 h2 := by
  subst heq; rfl

/-- **Core Split-Prime Supercongruence Theorem:**
For an odd prime $p \neq 7$ with $x^2 + 7 y^2 = p$, $r_2^2 = -7$ in $\mathbb{Z}/p^2\mathbb{Z}$,
and $\bar{\varpi} = x - y r_2 \equiv 0 \pmod p$, the integer Legendre evaluation
$z = (2^h P_h)(t_\alpha) \in \mathrm{QuadNeg7}(\mathbb{Z}/p^2\mathbb{Z})$ satisfies
$\phi_{r_2}(z^2) = 4^h (4 x^2 - 2 p)$ in $\mathbb{Z}/p^2\mathbb{Z}$! -/
lemma split_prime_legendre_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0) :
    let h := p / 2
    let inv2 : ZMod (p ^ 2) := (2 : ZMod (p ^ 2))⁻¹
    let tAlpha : QuadNeg7 (ZMod (p ^ 2)) := ⟨15 * inv2 ^ 4, 3 * inv2 ^ 4⟩
    let z : QuadNeg7 (ZMod (p ^ 2)) :=
      (intLegendre h).eval₂
        ((QuadNeg7.toQuad (ZMod (p ^ 2))).comp (Int.castRingHom (ZMod (p ^ 2)))) tAlpha
    phiR2 p r2 hr2 (z * z) = (4 : ZMod (p ^ 2)) ^ h * (4 * (x : ZMod (p ^ 2)) ^ 2 - 2 * (p : ZMod (p ^ 2))) := by
  classical
  intro h inv2 tAlpha z
  have hp : p.Prime := Fact.out
  have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * h + 1 = p := by omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hw_ne : O7.toK7 (wbar x y) ≠ 0 := wbar_toK7_ne_zero p x y hxy
  set a : ℤ := x + y
  set b : ℤ := 2 * y
  set P := pt a b
  set g := P.X
  set r := P.qX.c0
  set N := r.num
  set D := r.denom
  obtain ⟨hD0, hDg, hN_deg, hD_deg, hNp_sign, hDj⟩ := pt_wbar_poly_structure p hp2 x y hxy
  change D.eval 0 ≠ 0 at hD0
  change (D : PowerSeries K7) * g = (N : PowerSeries K7) at hDg
  change N.natDegree = p at hN_deg
  change D.natDegree ≤ p - 1 at hD_deg
  change N.coeff p = suK7 ^ h * D.coeff 0 ∨ N.coeff p = -(suK7 ^ h * D.coeff 0) at hNp_sign
  change ∀ j ≤ p, D.coeff j = (D.coeff 0 / N.coeff p) * suK7 ^ j * N.coeff (p - j) at hDj
  have hD0_c : D.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hpint_g : ∀ n, isPInt x y (PowerSeries.coeff n g) :=
    fun n => isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod (P.hX_half n)
  have hpint_LuD : ∀ n, isPInt x y (PowerSeries.coeff n LuDeriv) :=
    fun n => isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod (isHalfO7PS_LuDeriv n)
  have hwb_eq : (a : K7) - (b : K7) * piK7 = O7.toK7 (wbar x y) := by
    ext <;> simp [a, b, piK7, O7.toK7, wbar] <;> ring
  have hLu_g : PowerSeries.subst g Lu = PowerSeries.C (O7.toK7 (wbar x y)) * Lu := by
    rw [← hwb_eq]; exact subst_Lu_pt a b
  -- Step 1: Mod p vanishing of coeff k g for all k < p!
  have hg_mod_p : ∀ k < p, isPInt x y (PowerSeries.coeff k g / O7.toK7 (wbar x y)) := by
    -- Differentiate hLu_g: (LuDeriv ∘ g) * g' = C wbar * LuDeriv
    have hsub_g : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero P.hX0
    have hdiff : PowerSeries.subst g LuDeriv * PowerSeries.derivative (R := K7) g =
        PowerSeries.C (O7.toK7 (wbar x y)) * LuDeriv := by
      have hd := congrArg (PowerSeries.derivative (R := K7)) hLu_g
      rw [PowerSeries.derivative_subst hsub_g, derivative_Lu, ps_deriv_mul,
        PowerSeries.derivative_C, zero_mul, zero_add, derivative_Lu] at hd
      exact hd
    have hpint_subst_LuD : ∀ n, isPInt x y (PowerSeries.coeff n (PowerSeries.subst g LuDeriv)) := by
      intro n
      rw [PowerSeries.coeff_subst' hsub_g]
      have hfin : ∑ᶠ d : ℕ, PowerSeries.coeff d LuDeriv • PowerSeries.coeff n (g ^ d) =
          ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d LuDeriv * PowerSeries.coeff n (g ^ d) := by
        rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
        · refine Finset.sum_congr rfl fun d _ => rfl
        · intro d hd
          simp only [Function.mem_support, ne_eq] at hd
          simp only [Finset.coe_range, Set.mem_Iio]
          by_contra hge; push Not at hge
          apply hd
          rw [coeff_pow_eq_zero_of_lt P.hX0 d n (by omega), smul_zero]
      rw [hfin]
      exact isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod _ _ (fun d _ =>
        isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod (hpint_LuD d)
          (isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod (isHalfO7PS_pow P.hX_half d n)))
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hkp
      cases k with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, P.hX0, zero_div]
        exact isPInt_zero x y p hxy
      | succ m =>
        rw [← cast_toZMod2_eq_zero_iff p hp2 r2 hr2 x y hxy hwbar_mod (hpint_g (m + 1))]
        have hc := congrArg (PowerSeries.coeff m) hdiff
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_C_mul] at hc
        have hterm_all : ∀ ab : ℕ × ℕ,
            isPInt x y (PowerSeries.coeff ab.1 (PowerSeries.subst g LuDeriv) *
              PowerSeries.coeff ab.2 (PowerSeries.derivative (R := K7) g)) := fun ab => by
          rw [PowerSeries.coeff_derivative]
          exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod (hpint_subst_LuD ab.1)
            (isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod (hpint_g (ab.2 + 1))
              (isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod
                (isHalfO7_add (isHalfO7_natCast _) isHalfO7_one)))
        have hLHS_pint : isPInt x y (∑ ab ∈ Finset.antidiagonal m,
            PowerSeries.coeff ab.1 (PowerSeries.subst g LuDeriv) *
              PowerSeries.coeff ab.2 (PowerSeries.derivative (R := K7) g)) :=
          isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod _ _ (fun ab _ => hterm_all ab)
        have hRHS_pint : isPInt x y (O7.toK7 (wbar x y) * PowerSeries.coeff m LuDeriv) :=
          isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod (isPInt_of_O7 x y p hxy (wbar x y)) (hpint_LuD m)
        have htz : toZMod2 p hp2 r2 hr2 x y _ hLHS_pint = toZMod2 p hp2 r2 hr2 x y _ hRHS_pint :=
          toZMod2_congr p hp2 r2 hr2 x y hLHS_pint hRHS_pint hc
        have hRHS_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
            (toZMod2 p hp2 r2 hr2 x y _ hRHS_pint) = 0 := by
          rw [toZMod2_mul p hp2 r2 hr2 x y hxy hwbar_mod (isPInt_of_O7 x y p hxy (wbar x y)) (hpint_LuD m),
            toZMod2_of_O7 p hp2 r2 hr2 x y hxy hwbar_mod, map_mul, hwbar_mod, zero_mul]
        have hLHS_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
            (toZMod2 p hp2 r2 hr2 x y _ hLHS_pint) = 0 := by
          rw [htz, hRHS_mod]
        rw [toZMod2_sum p hp2 r2 hr2 x y hxy hwbar_mod _ _ hterm_all hLHS_pint, map_sum] at hLHS_mod
        rw [Finset.sum_eq_single (0, m)] at hLHS_mod
        · have h0_subst : PowerSeries.coeff 0 (PowerSeries.subst g LuDeriv) = 1 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff, ps_constantCoeff_subst_zero P.hX0,
              constantCoeff_LuDeriv]
          have hterm_eq : PowerSeries.coeff 0 (PowerSeries.subst g LuDeriv) *
              PowerSeries.coeff m (PowerSeries.derivative (R := K7) g) =
              PowerSeries.coeff (m + 1) g * O7.toK7 ((m + 1 : ℕ) : O7) := by
            rw [h0_subst, one_mul, PowerSeries.coeff_derivative, map_natCast, Nat.cast_add, Nat.cast_one]
          have hterm_pint : isPInt x y (PowerSeries.coeff (m + 1) g * O7.toK7 ((m + 1 : ℕ) : O7)) :=
            isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod (hpint_g (m + 1)) (isPInt_of_O7 x y p hxy _)
          have hcast_term : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
              (toZMod2 p hp2 r2 hr2 x y (PowerSeries.coeff (m + 1) g * O7.toK7 ((m + 1 : ℕ) : O7))
                hterm_pint) = 0 := by
            have htz0 : toZMod2 p hp2 r2 hr2 x y
                (PowerSeries.coeff (m + 1) g * O7.toK7 ((m + 1 : ℕ) : O7)) hterm_pint =
                toZMod2 p hp2 r2 hr2 x y
                  (PowerSeries.coeff (0, m).1 (PowerSeries.subst g LuDeriv) *
                    PowerSeries.coeff (0, m).2 (PowerSeries.derivative (R := K7) g)) (hterm_all (0, m)) :=
              toZMod2_congr p hp2 r2 hr2 x y hterm_pint (hterm_all (0, m)) hterm_eq.symm
            rw [htz0]; exact hLHS_mod
          rw [toZMod2_mul p hp2 r2 hr2 x y hxy hwbar_mod (hpint_g (m + 1)) (isPInt_of_O7 x y p hxy _),
            toZMod2_of_O7 p hp2 r2 hr2 x y hxy hwbar_mod, map_natCast, map_mul, map_natCast] at hcast_term
          have hm1_ne : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
            intro h0
            have hdvd := (ZMod.natCast_eq_zero_iff (m + 1) p).mp h0
            exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hkp hdvd
          exact (mul_eq_zero.mp hcast_term).resolve_right hm1_ne
        · intro ab hab hne
          have hsum := Finset.mem_antidiagonal.mp hab
          have hab2_lt : ab.2 + 1 < m + 1 := by
            by_contra hge
            apply hne; ext <;> dsimp <;> omega
          have hdiv := ih (ab.2 + 1) hab2_lt (by omega)
          rw [← cast_toZMod2_eq_zero_iff p hp2 r2 hr2 x y hxy hwbar_mod (hpint_g (ab.2 + 1))] at hdiv
          have hprod_eq : PowerSeries.coeff ab.1 (PowerSeries.subst g LuDeriv) *
              PowerSeries.coeff ab.2 (PowerSeries.derivative (R := K7) g) =
              PowerSeries.coeff ab.1 (PowerSeries.subst g LuDeriv) *
                (PowerSeries.coeff (ab.2 + 1) g * O7.toK7 ((ab.2 + 1 : ℕ) : O7)) := by
            rw [PowerSeries.coeff_derivative, map_natCast, Nat.cast_add, Nat.cast_one]
          have hp1 := hpint_subst_LuD ab.1
          have hp2' := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod (hpint_g (ab.2 + 1))
            (isPInt_of_O7 x y p hxy ((ab.2 + 1 : ℕ) : O7))
          have hp12 := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod hp1 hp2'
          have htz_eq : toZMod2 p hp2 r2 hr2 x y
              (PowerSeries.coeff ab.1 (PowerSeries.subst g LuDeriv) *
                PowerSeries.coeff ab.2 (PowerSeries.derivative (R := K7) g)) (hterm_all ab) =
              toZMod2 p hp2 r2 hr2 x y _ hp12 :=
            toZMod2_congr p hp2 r2 hr2 x y (hterm_all ab) hp12 hprod_eq
          rw [htz_eq, toZMod2_mul p hp2 r2 hr2 x y hxy hwbar_mod hp1 hp2',
            toZMod2_mul p hp2 r2 hr2 x y hxy hwbar_mod (hpint_g (ab.2 + 1)) (isPInt_of_O7 x y p hxy _),
            map_mul, map_mul, hdiv, zero_mul, mul_zero]
        · intro hm; exfalso; exact hm (Finset.mem_antidiagonal.mpr (zero_add m))
  -- Step 2: Primitive scaling of (N, D) in R_p[X] using K7_factor_wbar!
  let coeffPair : Fin (2 * (p + 1)) → K7 := fun i =>
    if hlt : i.val < p + 1 then N.coeff i.val else D.coeff (i.val - (p + 1))
  let nzIdx : Finset (Fin (2 * (p + 1))) :=
    Finset.univ.filter (fun i => coeffPair i ≠ 0)
  have hmem_nz : ∀ i ∈ nzIdx, coeffPair i ≠ 0 := by
    intro i hi; simp [nzIdx] at hi; exact hi
  have hnz_nonempty : nzIdx.Nonempty := by
    refine ⟨⟨p + 1, by omega⟩, ?_⟩
    simp [nzIdx, coeffPair, hD0_c]
  let valOf : (i : Fin (2 * (p + 1))) → coeffPair i ≠ 0 → ℤ := fun i hi =>
    (K7_factor_wbar p x y hxy (coeffPair i) hi).choose
  let valSet : Finset ℤ := nzIdx.attach.image (fun i => valOf i.1 (hmem_nz i.1 i.2))
  have hval_nonempty : valSet.Nonempty := hnz_nonempty.attach.image _
  let e : ℤ := valSet.min' hval_nonempty
  set N1 : Polynomial K7 := C (O7.toK7 (wbar x y) ^ (-e)) * N
  set D1 : Polynomial K7 := C (O7.toK7 (wbar x y) ^ (-e)) * D
  have hN1_pint : ∀ k, isPInt x y (N1.coeff k) := by
    intro k
    rw [Polynomial.coeff_C_mul]
    by_cases hkp : k < p + 1
    · by_cases h0 : N.coeff k = 0
      · rw [h0, mul_zero]; exact isPInt_zero x y p hxy
      · let idx : Fin (2 * (p + 1)) := ⟨k, by omega⟩
        have hcp : coeffPair idx = N.coeff k := by dsimp only [coeffPair, idx]; rw [dif_pos hkp]
        have hmem : idx ∈ nzIdx := by
          simp only [nzIdx, Finset.mem_filter, Finset.mem_univ, true_and, hcp]; exact h0
        have hhi : coeffPair idx ≠ 0 := hmem_nz idx hmem
        have he_le : e ≤ valOf idx hhi :=
          Finset.min'_le valSet _ (Finset.mem_image.mpr ⟨⟨idx, hmem⟩, Finset.mem_attach _ _, rfl⟩)
        have hspec := (K7_factor_wbar p x y hxy (coeffPair idx) hhi).choose_spec
        obtain ⟨a0, b0, ha0, hb0, hfac⟩ := hspec
        have hdiff : 0 ≤ valOf idx hhi - e := by omega
        lift (valOf idx hhi - e) to ℕ using hdiff with m hm
        have hmul_eq : O7.toK7 (wbar x y) ^ (-e) * N.coeff k =
            O7.toK7 (wbar x y ^ m * a0) / O7.toK7 b0 := by
          rw [← hcp, hfac, ← mul_assoc, ← zpow_add₀ hw_ne]
          have hexp : -e + valOf idx hhi = (m : ℤ) := by omega
          rw [hexp, zpow_natCast, map_mul, map_pow, mul_div_assoc']
        exact ⟨wbar x y ^ m * a0, b0, hb0, hmul_eq⟩
    · have h0 : N.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, mul_zero]; exact isPInt_zero x y p hxy
  have hD1_pint : ∀ k, isPInt x y (D1.coeff k) := by
    intro k
    rw [Polynomial.coeff_C_mul]
    by_cases hkp : k < p + 1
    · by_cases h0 : D.coeff k = 0
      · rw [h0, mul_zero]; exact isPInt_zero x y p hxy
      · let idx : Fin (2 * (p + 1)) := ⟨p + 1 + k, by omega⟩
        have hcp : coeffPair idx = D.coeff k := by
          dsimp only [coeffPair, idx]; rw [dif_neg (by omega), Nat.add_sub_cancel_left]
        have hmem : idx ∈ nzIdx := by
          simp only [nzIdx, Finset.mem_filter, Finset.mem_univ, true_and, hcp]; exact h0
        have hhi : coeffPair idx ≠ 0 := hmem_nz idx hmem
        have he_le : e ≤ valOf idx hhi :=
          Finset.min'_le valSet _ (Finset.mem_image.mpr ⟨⟨idx, hmem⟩, Finset.mem_attach _ _, rfl⟩)
        have hspec := (K7_factor_wbar p x y hxy (coeffPair idx) hhi).choose_spec
        obtain ⟨a0, b0, ha0, hb0, hfac⟩ := hspec
        have hdiff : 0 ≤ valOf idx hhi - e := by omega
        lift (valOf idx hhi - e) to ℕ using hdiff with m hm
        have hmul_eq : O7.toK7 (wbar x y) ^ (-e) * D.coeff k =
            O7.toK7 (wbar x y ^ m * a0) / O7.toK7 b0 := by
          rw [← hcp, hfac, ← mul_assoc, ← zpow_add₀ hw_ne]
          have hexp : -e + valOf idx hhi = (m : ℤ) := by omega
          rw [hexp, zpow_natCast, map_mul, map_pow, mul_div_assoc']
        exact ⟨wbar x y ^ m * a0, b0, hb0, hmul_eq⟩
    · have h0 : D.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, mul_zero]; exact isPInt_zero x y p hxy
  have hprim : (∃ k ≤ p, ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (toZMod2 p hp2 r2 hr2 x y (N1.coeff k) (hN1_pint k)) ≠ 0) ∨
    (∃ k ≤ p, ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (toZMod2 p hp2 r2 hr2 x y (D1.coeff k) (hD1_pint k)) ≠ 0) := by
    have he_mem : e ∈ valSet := Finset.min'_mem valSet hval_nonempty
    obtain ⟨⟨idx, hmem⟩, _, hveq⟩ := Finset.mem_image.mp he_mem
    have hhi : coeffPair idx ≠ 0 := hmem_nz idx hmem
    have hspec := (K7_factor_wbar p x y hxy (coeffPair idx) hhi).choose_spec
    obtain ⟨a0, b0, ha0, hb0, hfac⟩ := hspec
    have heq_unit : O7.toK7 (wbar x y) ^ (-e) * coeffPair idx = O7.toK7 a0 / O7.toK7 b0 := by
      rw [hfac, ← mul_assoc, ← zpow_add₀ hw_ne]
      have h0 : -e + valOf idx hhi = 0 := by change valOf idx hhi = e at hveq; omega
      rw [h0, zpow_zero, one_mul]
    have hcast_ne : ∀ (hpi : isPInt x y (O7.toK7 (wbar x y) ^ (-e) * coeffPair idx)),
        ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
          (toZMod2 p hp2 r2 hr2 x y _ hpi) ≠ 0 := by
      intro hpi h0
      rw [toZMod2_eq_of_eq p hp2 r2 hr2 x y hxy hwbar_mod hpi a0 b0 hb0 heq_unit, map_mul] at h0
      have hu_b0 : IsUnit (evalO7 p hp2 r2 hr2 b0) :=
        (isUnit_zmod_sq_iff p _).mpr
          (mt (evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod b0).mp hb0)
      have hbi : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
          ((evalO7 p hp2 r2 hr2 b0)⁻¹) ≠ 0 := by
        intro hb0i
        have h1 := congrArg (ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p))
          (ZMod.mul_inv_of_unit _ hu_b0)
        rw [map_mul, hb0i, mul_zero, map_one] at h1
        exact zero_ne_one h1
      have ha0_mod := (mul_eq_zero.mp h0).resolve_right hbi
      exact ha0 ((evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod a0).mp ha0_mod)
    by_cases hlt : idx.val < p + 1
    · left
      refine ⟨idx.val, by omega, ?_⟩
      have hcp : coeffPair idx = N.coeff idx.val := by dsimp only [coeffPair]; rw [dif_pos hlt]
      have h1 : N1.coeff idx.val = O7.toK7 (wbar x y) ^ (-e) * coeffPair idx := by
        rw [hcp, Polynomial.coeff_C_mul]
      have hpi' : isPInt x y (O7.toK7 (wbar x y) ^ (-e) * coeffPair idx) := h1 ▸ hN1_pint idx.val
      have htz := toZMod2_congr p hp2 r2 hr2 x y (hN1_pint idx.val) hpi' h1
      rw [htz]; exact hcast_ne hpi'
    · right
      refine ⟨idx.val - (p + 1), by omega, ?_⟩
      have hcp : coeffPair idx = D.coeff (idx.val - (p + 1)) := by
        dsimp only [coeffPair]; rw [dif_neg hlt]
      have h1 : D1.coeff (idx.val - (p + 1)) = O7.toK7 (wbar x y) ^ (-e) * coeffPair idx := by
        rw [hcp, Polynomial.coeff_C_mul]
      have hpi' : isPInt x y (O7.toK7 (wbar x y) ^ (-e) * coeffPair idx) :=
        h1 ▸ hD1_pint (idx.val - (p + 1))
      have htz := toZMod2_congr p hp2 r2 hr2 x y (hD1_pint (idx.val - (p + 1))) hpi' h1
      rw [htz]; exact hcast_ne hpi'
  -- Step 3: D1 * g = N1 => N1_k ≡ 0 (mod p) for k < p, D1_j ≡ 0 (mod p) for 1 ≤ j ≤ p => D1_0 is a unit!
  have hD1g : (D1 : PowerSeries K7) * g = (N1 : PowerSeries K7) := by
    simp only [D1, N1, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, hDg]
  have hN1_lt_mod : ∀ k < p, ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (toZMod2 p hp2 r2 hr2 x y (N1.coeff k) (hN1_pint k)) = 0 := by
    intro k hkp
    rw [cast_toZMod2_eq_zero_iff p hp2 r2 hr2 x y hxy hwbar_mod (hN1_pint k)]
    have hc := congrArg (PowerSeries.coeff k) hD1g
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at hc
    rw [← hc, Finset.sum_div]
    apply isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod
    intro ab hab
    have hsum := Finset.mem_antidiagonal.mp hab
    rw [Polynomial.coeff_coe, mul_div_assoc]
    exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod (hD1_pint ab.1) (hg_mod_p ab.2 (by omega))
  have hD1_gt_mod : ∀ j, 1 ≤ j → j ≤ p →
      ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
        (toZMod2 p hp2 r2 hr2 x y (D1.coeff j) (hD1_pint j)) = 0 := by
    intro j hj1 hjp
    rw [cast_toZMod2_eq_zero_iff p hp2 r2 hr2 x y hxy hwbar_mod (hD1_pint j)]
    have h1 := hDj j hjp
    have hratio : D.coeff 0 / N.coeff p = suK7 ^ (-(h : ℤ)) ∨
        D.coeff 0 / N.coeff p = -(suK7 ^ (-(h : ℤ))) := by
      rcases hNp_sign with hpos | hneg
      · left; rw [hpos, zpow_neg, zpow_natCast]; field_simp [hD0_c, pow_ne_zero h suK7_ne_zero]
      · right; rw [hneg, zpow_neg, zpow_natCast, div_neg]; congr 1
        field_simp [hD0_c, pow_ne_zero h suK7_ne_zero]
    have hN1_div : isPInt x y (N1.coeff (p - j) / O7.toK7 (wbar x y)) :=
      (cast_toZMod2_eq_zero_iff p hp2 r2 hr2 x y hxy hwbar_mod (hN1_pint (p - j))).mp
        (hN1_lt_mod (p - j) (by omega))
    rcases hratio with hr | hr
    · have hD1j : D1.coeff j / O7.toK7 (wbar x y) =
          suK7 ^ ((j : ℤ) - (h : ℤ)) * (N1.coeff (p - j) / O7.toK7 (wbar x y)) := by
        simp only [D1, N1, Polynomial.coeff_C_mul, h1, hr, zpow_neg, zpow_sub₀ suK7_ne_zero,
          zpow_natCast, div_eq_mul_inv]
        ring
      rw [hD1j]
      exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod
        (isPInt_suK7_zpow p hp2 r2 hr2 x y hxy hwbar_mod _) hN1_div
    · have hD1j : D1.coeff j / O7.toK7 (wbar x y) =
          -(suK7 ^ ((j : ℤ) - (h : ℤ)) * (N1.coeff (p - j) / O7.toK7 (wbar x y))) := by
        simp only [D1, N1, Polynomial.coeff_C_mul, h1, hr, zpow_neg, zpow_sub₀ suK7_ne_zero,
          zpow_natCast, div_eq_mul_inv]
        ring
      rw [hD1j]
      exact isPInt_neg (isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod
        (isPInt_suK7_zpow p hp2 r2 hr2 x y hxy hwbar_mod _) hN1_div)
  have hD1_0_unit : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (toZMod2 p hp2 r2 hr2 x y (D1.coeff 0) (hD1_pint 0)) ≠ 0 := by
    intro hD1_0_zero
    have hD1_0_div : isPInt x y (D1.coeff 0 / O7.toK7 (wbar x y)) :=
      (cast_toZMod2_eq_zero_iff p hp2 r2 hr2 x y hxy hwbar_mod (hD1_pint 0)).mp hD1_0_zero
    have hN1_p_zero : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
        (toZMod2 p hp2 r2 hr2 x y (N1.coeff p) (hN1_pint p)) = 0 := by
      rw [cast_toZMod2_eq_zero_iff p hp2 r2 hr2 x y hxy hwbar_mod (hN1_pint p)]
      rcases hNp_sign with hpos | hneg
      · have heq : N1.coeff p / O7.toK7 (wbar x y) =
            suK7 ^ (h : ℤ) * (D1.coeff 0 / O7.toK7 (wbar x y)) := by
          simp only [N1, D1, Polynomial.coeff_C_mul, hpos, zpow_natCast]; ring
        rw [heq]
        exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod
          (isPInt_suK7_zpow p hp2 r2 hr2 x y hxy hwbar_mod h) hD1_0_div
      · have heq : N1.coeff p / O7.toK7 (wbar x y) =
            -(suK7 ^ (h : ℤ) * (D1.coeff 0 / O7.toK7 (wbar x y))) := by
          simp only [N1, D1, Polynomial.coeff_C_mul, hneg, zpow_natCast]; ring
        rw [heq]
        exact isPInt_neg (isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod
          (isPInt_suK7_zpow p hp2 r2 hr2 x y hxy hwbar_mod h) hD1_0_div)
    rcases hprim with ⟨k, hkp, hne⟩ | ⟨k, hkp, hne⟩
    · by_cases hkeq : k = p
      · subst hkeq; exact hne hN1_p_zero
      · exact hne (hN1_lt_mod k (by omega))
    · by_cases hk0 : k = 0
      · subst hk0; exact hne hD1_0_zero
      · exact hne (hD1_gt_mod k (by omega) hkp)
  -- Step 4: Normalize by unit D1_0 => N2_p = ± suK7^h, D2_0 = 1, D2_i ≡ 0 (mod p) for i ≥ 1!
  set N2 : Polynomial K7 := C (D1.coeff 0)⁻¹ * N1
  set D2 : Polynomial K7 := C (D1.coeff 0)⁻¹ * D1
  have hD1_0_ne : D1.coeff 0 ≠ 0 := by
    simp only [D1, Polynomial.coeff_C_mul]
    exact mul_ne_zero (zpow_ne_zero (-e) hw_ne) hD0_c
  have hD2_0 : D2.coeff 0 = 1 := by
    simp only [D2, Polynomial.coeff_C_mul, inv_mul_cancel₀ hD1_0_ne]
  have hD2_div_wbar : ∀ i, 1 ≤ i → isPInt x y (D2.coeff i / O7.toK7 (wbar x y)) := by
    intro i hi1
    by_cases hip : i ≤ p
    · have hD1i_div : isPInt x y (D1.coeff i / O7.toK7 (wbar x y)) :=
        (cast_toZMod2_eq_zero_iff p hp2 r2 hr2 x y hxy hwbar_mod (hD1_pint i)).mp
          (hD1_gt_mod i hi1 hip)
      have heq : D2.coeff i / O7.toK7 (wbar x y) = (D1.coeff i / O7.toK7 (wbar x y)) / D1.coeff 0 := by
        simp only [D2, Polynomial.coeff_C_mul]; ring
      rw [heq]
      exact isPInt_div_of_cast_ne_zero p hp2 r2 hr2 x y hxy hwbar_mod hD1i_div (hD1_pint 0) hD1_0_unit
    · have h0 : D.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hD20 : D2.coeff i = 0 := by simp only [D2, D1, Polynomial.coeff_C_mul, h0, mul_zero]
      rw [hD20, zero_div]; exact isPInt_zero x y p hxy
  have hN2_p : N2.coeff p = suK7 ^ h ∨ N2.coeff p = -(suK7 ^ h) := by
    have hwD : O7.toK7 (wbar x y) ^ (-e) * D.coeff 0 ≠ 0 :=
      mul_ne_zero (zpow_ne_zero (-e) hw_ne) hD0_c
    simp only [N2, N1, D1, Polynomial.coeff_C_mul]
    rcases hNp_sign with hpos | hneg
    · left
      rw [hpos]
      calc (O7.toK7 (wbar x y) ^ (-e) * D.coeff 0)⁻¹ *
            (O7.toK7 (wbar x y) ^ (-e) * (suK7 ^ h * D.coeff 0))
          = ((O7.toK7 (wbar x y) ^ (-e) * D.coeff 0)⁻¹ *
              (O7.toK7 (wbar x y) ^ (-e) * D.coeff 0)) * suK7 ^ h := by ring
        _ = suK7 ^ h := by rw [inv_mul_cancel₀ hwD, one_mul]
    · right
      rw [hneg]
      calc (O7.toK7 (wbar x y) ^ (-e) * D.coeff 0)⁻¹ *
            (O7.toK7 (wbar x y) ^ (-e) * -(suK7 ^ h * D.coeff 0))
          = -(((O7.toK7 (wbar x y) ^ (-e) * D.coeff 0)⁻¹ *
              (O7.toK7 (wbar x y) ^ (-e) * D.coeff 0)) * suK7 ^ h) := by ring
        _ = -(suK7 ^ h) := by rw [inv_mul_cancel₀ hwD, one_mul]
  have hD2g : (D2 : PowerSeries K7) * g = (N2 : PowerSeries K7) := by
    simp only [D2, N2, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, hD1g]
  -- Step 5: Read [x^p] of N2 = D2 * g mod p^2 => toZMod2 g_p = ± toZMod2 (suK7^h)!
  have hgp_mod2 : toZMod2 p hp2 r2 hr2 x y (PowerSeries.coeff p g) (hpint_g p) =
      toZMod2 p hp2 r2 hr2 x y (suK7 ^ h) (isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod
        (isHalfO7_pow isHalfO7_suK7 h)) ∨
    toZMod2 p hp2 r2 hr2 x y (PowerSeries.coeff p g) (hpint_g p) =
      -toZMod2 p hp2 r2 hr2 x y (suK7 ^ h) (isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod
        (isHalfO7_pow isHalfO7_suK7 h)) := by
    have hc := congrArg (PowerSeries.coeff p) hD2g
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at hc
    have hdiff_sq : isPInt x y ((N2.coeff p - PowerSeries.coeff p g) / O7.toK7 (wbar x y) ^ 2) := by
      rw [← hc, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (D2 : PowerSeries K7) * PowerSeries.coeff j g),
        Finset.sum_range_succ']
      simp only [Nat.sub_zero, Polynomial.coeff_coe, hD2_0, one_mul, add_sub_cancel_right, Finset.sum_div]
      apply isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod
      intro i hi
      have hip : i < p := Finset.mem_range.mp hi
      have hsplit : (D2.coeff (i + 1) * PowerSeries.coeff (p - (i + 1)) g) / O7.toK7 (wbar x y) ^ 2 =
          (D2.coeff (i + 1) / O7.toK7 (wbar x y)) *
          (PowerSeries.coeff (p - (i + 1)) g / O7.toK7 (wbar x y)) := by
        rw [sq, mul_div_mul_comm]
      rw [hsplit]
      exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod
        (hD2_div_wbar (i + 1) (by omega)) (hg_mod_p (p - (i + 1)) (by omega))
    have hsuh_pint : isPInt x y (suK7 ^ h) :=
      isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod (isHalfO7_pow isHalfO7_suK7 h)
    have hN2p_pint : isPInt x y (N2.coeff p) := by
      rcases hN2_p with hpos | hneg
      · rw [hpos]; exact hsuh_pint
      · rw [hneg]; exact isPInt_neg hsuh_pint
    have hsub_pint := isPInt_sub p hp2 r2 hr2 x y hxy hwbar_mod hN2p_pint (hpint_g p)
    have hzero := toZMod2_eq_zero_of_isPInt_div_wbar_sq p hp2 r2 hr2 x y hxy hwbar_mod hsub_pint hdiff_sq
    rw [toZMod2_sub p hp2 r2 hr2 x y hxy hwbar_mod hN2p_pint (hpint_g p)] at hzero
    have heq := (sub_eq_zero.mp hzero).symm
    rcases hN2_p with hpos | hneg
    · left; rw [heq]; exact toZMod2_congr p hp2 r2 hr2 x y hN2p_pint hsuh_pint hpos
    · right
      rw [heq]
      have h1 := toZMod2_congr p hp2 r2 hr2 x y hN2p_pint (isPInt_neg hsuh_pint) hneg
      rw [h1, toZMod2_neg p hp2 r2 hr2 x y hxy hwbar_mod hsuh_pint]
  -- Step 6: Read [x^p] of wconj * subst g Lu = p * Lu mod p^2 => toZMod2 (wconj * g_p) = toZMod2 (Acoeff h)!
  have hgp_wconj : evalO7 p hp2 r2 hr2 (wconj x y) *
      toZMod2 p hp2 r2 hr2 x y (PowerSeries.coeff p g) (hpint_g p) =
      toZMod2 p hp2 r2 hr2 x y (Acoeff h)
        (isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod (isHalfO7_Acoeff h)) := by
    have hsub_g : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero P.hX0
    have hmul_wconj : PowerSeries.C (O7.toK7 (wconj x y)) * PowerSeries.subst g Lu =
        PowerSeries.C (p : K7) * Lu := by
      rw [hLu_g, ← mul_assoc, ← map_mul, ← map_mul, mul_comm (wconj x y),
        wbar_mul_wconj p x y hxy, map_natCast]
    have hcp := congrArg (PowerSeries.coeff p) hmul_wconj
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_subst' hsub_g] at hcp
    have hRHS_p : (p : K7) * PowerSeries.coeff p Lu = Acoeff h := by
      simp only [Lu, PowerSeries.coeff_mk, if_pos hodd_p]
      have hp_ne : (p : K7) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [mul_div_cancel₀ _ hp_ne]
    rw [hRHS_p] at hcp
    have hfin : ∑ᶠ d : ℕ, PowerSeries.coeff d Lu • PowerSeries.coeff p (g ^ d) =
        ∑ d ∈ Finset.range (p + 1), PowerSeries.coeff d Lu * PowerSeries.coeff p (g ^ d) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (p + 1))]
      · refine Finset.sum_congr rfl fun d _ => rfl
      · intro d hd
        simp only [Function.mem_support, ne_eq] at hd
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra hge; push Not at hge
        apply hd
        rw [coeff_pow_eq_zero_of_lt P.hX0 d p (by omega), smul_zero]
    rw [hfin, Finset.mul_sum] at hcp
    -- Split sum over d ∈ range (p + 1): d = 0, d = 1, 2 ≤ d < p, d = p!
    have hg1 : PowerSeries.coeff 1 g = O7.toK7 (wbar x y) := by
      have hc1' := congrArg (PowerSeries.coeff 1) hLu_g
      rw [PowerSeries.coeff_subst' hsub_g, PowerSeries.coeff_C_mul] at hc1'
      have hLu1 : PowerSeries.coeff 1 Lu = 1 := by simp [Lu, Acoeff_zero]
      have hfin1 : ∑ᶠ d : ℕ, PowerSeries.coeff d Lu • PowerSeries.coeff 1 (g ^ d) =
          PowerSeries.coeff 1 g := by
        rw [finsum_eq_single _ 1]
        · simp [hLu1]
        · intro d hd
          cases d with
          | zero => simp [Lu]
          | succ d =>
            rw [coeff_pow_eq_zero_of_lt P.hX0 (d + 1) 1 (by omega), smul_zero]
      rw [hfin1, hLu1, mul_one] at hc1'
      exact hc1'
    have hpow_div_wbar : ∀ k ≥ 1, ∀ m < p, isPInt x y (PowerSeries.coeff m (g ^ k) / O7.toK7 (wbar x y)) := by
      intro k hk m hm
      cases k with
      | zero => omega
      | succ k =>
        rw [pow_succ', PowerSeries.coeff_mul, Finset.sum_div]
        apply isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod
        intro ab hab
        have hsum := Finset.mem_antidiagonal.mp hab
        rw [mul_div_right_comm]
        exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod
          (hg_mod_p ab.1 (by omega))
          (isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod (isHalfO7PS_pow P.hX_half k ab.2))
    have hmid_div_sq : ∀ d ∈ Finset.range (p + 1), d ≠ 1 →
        isPInt x y ((O7.toK7 (wconj x y) * (PowerSeries.coeff d Lu * PowerSeries.coeff p (g ^ d))) /
          O7.toK7 (wbar x y) ^ 2) := by
      intro d hd hd1
      have hdp : d ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      cases d with
      | zero =>
        simp [Lu, isPInt_zero x y p hxy]
      | succ d =>
        by_cases hdeq : d + 1 = p
        · rw [hdeq, coeff_pow_diag P.hX0 p, hg1]
          simp only [Lu, PowerSeries.coeff_mk, if_pos hodd_p]
          have hp_ne : (p : K7) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have hwc_wb : O7.toK7 (wconj x y) * O7.toK7 (wbar x y) = (p : K7) := by
            rw [← map_mul, mul_comm, wbar_mul_wconj p x y hxy, map_natCast]
          have hsimp : (O7.toK7 (wconj x y) * (Acoeff h / (p : K7) * O7.toK7 (wbar x y) ^ p)) /
              O7.toK7 (wbar x y) ^ 2 = Acoeff h * O7.toK7 (wbar x y) ^ (p - 3) := by
            have hp3_eq : p = 1 + 2 + (p - 3) := by omega
            have hpow_p : O7.toK7 (wbar x y) ^ p =
                O7.toK7 (wbar x y) * O7.toK7 (wbar x y) ^ 2 * O7.toK7 (wbar x y) ^ (p - 3) := by
              conv_lhs => rw [hp3_eq, pow_add, pow_add, pow_one]
            rw [hpow_p]
            have h1 : O7.toK7 (wconj x y) * (Acoeff h / (p : K7) *
                (O7.toK7 (wbar x y) * O7.toK7 (wbar x y) ^ 2 * O7.toK7 (wbar x y) ^ (p - 3))) =
                (O7.toK7 (wconj x y) * O7.toK7 (wbar x y)) / (p : K7) *
                  (Acoeff h * O7.toK7 (wbar x y) ^ (p - 3)) * O7.toK7 (wbar x y) ^ 2 := by ring
            rw [h1, hwc_wb, div_self hp_ne, one_mul, mul_div_cancel_right₀ _ (pow_ne_zero 2 hw_ne)]
          rw [hsimp]
          exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod
            (isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod (isHalfO7_Acoeff h))
            (isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod (isPInt_of_O7 x y p hxy (wbar x y)) (p - 3))
        · have hd_lt : d + 1 < p := by omega
          have hd_ge2 : 2 ≤ d + 1 := by omega
          -- coeff (d+1) Lu is isPInt (since d+1 < p => p ∤ d+1)!
          have hLud_pint : isPInt x y (PowerSeries.coeff (d + 1) Lu) := by
            simp only [Lu, PowerSeries.coeff_mk]
            split_ifs with hodd_d
            · have hndvd : ¬ wbar x y ∣ ((d + 1 : ℕ) : O7) := by
                intro hdvd
                have h0 := (evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod _).mpr hdvd
                rw [map_natCast, map_natCast] at h0
                have hpdvd := (ZMod.natCast_eq_zero_iff (d + 1) p).mp h0
                exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos d) hd_lt hpdvd
              have hinv : isPInt x y ((((d + 1 : ℕ) : K7))⁻¹) :=
                ⟨1, ((d + 1 : ℕ) : O7), hndvd, by simp [one_div]⟩
              rw [div_eq_mul_inv]
              exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod
                (isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod (isHalfO7_Acoeff _)) hinv
            · exact isPInt_zero x y p hxy
          -- coeff p (g ^ (d+1)) / wbar^2 is isPInt!
          have hgp_sq : isPInt x y (PowerSeries.coeff p (g ^ (d + 1)) / O7.toK7 (wbar x y) ^ 2) := by
            rw [pow_succ', PowerSeries.coeff_mul, Finset.sum_div]
            apply isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod
            intro ab hab
            have hsum := Finset.mem_antidiagonal.mp hab
            by_cases ha0 : ab.1 = 0
            · rw [ha0, PowerSeries.coeff_zero_eq_constantCoeff, P.hX0, zero_mul, zero_div]
              exact isPInt_zero x y p hxy
            · by_cases hb0 : ab.2 = 0
              · rw [hb0, coeff_pow_eq_zero_of_lt P.hX0 d 0 (by omega), mul_zero, zero_div]
                exact isPInt_zero x y p hxy
              · have hsplit : (PowerSeries.coeff ab.1 g * PowerSeries.coeff ab.2 (g ^ d)) /
                    O7.toK7 (wbar x y) ^ 2 =
                    (PowerSeries.coeff ab.1 g / O7.toK7 (wbar x y)) *
                    (PowerSeries.coeff ab.2 (g ^ d) / O7.toK7 (wbar x y)) := by
                  rw [sq, mul_div_mul_comm]
                rw [hsplit]
                exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod
                  (hg_mod_p ab.1 (by omega)) (hpow_div_wbar d (by omega) ab.2 (by omega))
          have hrearr : (O7.toK7 (wconj x y) * (PowerSeries.coeff (d + 1) Lu * PowerSeries.coeff p (g ^ (d + 1)))) /
              O7.toK7 (wbar x y) ^ 2 =
              (O7.toK7 (wconj x y) * PowerSeries.coeff (d + 1) Lu) *
                (PowerSeries.coeff p (g ^ (d + 1)) / O7.toK7 (wbar x y) ^ 2) := by ring
          rw [hrearr]
          exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod
            (isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod (isPInt_of_O7 x y p hxy (wconj x y)) hLud_pint)
            hgp_sq
    have hAh_pint : isPInt x y (Acoeff h) :=
      isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod (isHalfO7_Acoeff h)
    have hwc_gp_pint : isPInt x y (O7.toK7 (wconj x y) * PowerSeries.coeff p g) :=
      isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod (isPInt_of_O7 x y p hxy (wconj x y)) (hpint_g p)
    have hdiff_sq : isPInt x y ((Acoeff h - O7.toK7 (wconj x y) * PowerSeries.coeff p g) /
        O7.toK7 (wbar x y) ^ 2) := by
      have h1mem : 1 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
      have hterm1 : O7.toK7 (wconj x y) * (PowerSeries.coeff 1 Lu * PowerSeries.coeff p (g ^ 1)) =
          O7.toK7 (wconj x y) * PowerSeries.coeff p g := by
        simp [Lu, Acoeff_zero]
      have hsub_eq : Acoeff h - O7.toK7 (wconj x y) * PowerSeries.coeff p g =
          ∑ d ∈ (Finset.range (p + 1)).erase 1,
            O7.toK7 (wconj x y) * (PowerSeries.coeff d Lu * PowerSeries.coeff p (g ^ d)) := by
        rw [← hcp, ← Finset.add_sum_erase _ _ h1mem, hterm1, add_sub_cancel_left]
      rw [hsub_eq, Finset.sum_div]
      exact isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod _ _ (fun d hd =>
        hmid_div_sq d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd))
    have hzero := toZMod2_eq_zero_of_isPInt_div_wbar_sq p hp2 r2 hr2 x y hxy hwbar_mod
      (isPInt_sub p hp2 r2 hr2 x y hxy hwbar_mod hAh_pint hwc_gp_pint) hdiff_sq
    rw [toZMod2_sub p hp2 r2 hr2 x y hxy hwbar_mod hAh_pint hwc_gp_pint,
      toZMod2_mul p hp2 r2 hr2 x y hxy hwbar_mod (isPInt_of_O7 x y p hxy (wconj x y)) (hpint_g p),
      toZMod2_of_O7 p hp2 r2 hr2 x y hxy hwbar_mod] at hzero
    exact (sub_eq_zero.mp hzero).symm
  -- Step 7: Relate toZMod2 (Acoeff h) to phiR2 p r2 hr2 z, cancel suK7^h, square!
  have hsuh_pint : isPInt x y (suK7 ^ h) :=
    isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod (isHalfO7_pow isHalfO7_suK7 h)
  have hAh_pint : isPInt x y (Acoeff h) :=
    isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod (isHalfO7_Acoeff h)
  have h2_pint : isPInt x y ((2 : K7) ^ h) :=
    isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod (isHalfO7_pow (isHalfO7_natCast 2) h)
  have htA_pint : isPInt x y tAlphaK7 :=
    isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod isHalfO7_tAlphaK7
  have h2_inv2 : (2 : ZMod (p ^ 2)) * inv2 = 1 := two_mul_inv_zmod_pow (m := 2) hp hp2
  have htA_zmod : toZMod2 p hp2 r2 hr2 x y tAlphaK7 htA_pint = phiR2 p r2 hr2 tAlpha := by
    have ht_eq : tAlphaK7 = O7.toK7 ⟨6, 3⟩ / O7.toK7 ((2 : O7) ^ 3) := by
      rw [eq_div_iff (by
        intro h0
        rw [map_pow, map_ofNat] at h0
        exact pow_ne_zero 3 two_ne_zero_K7 h0)]
      rw [map_pow, map_ofNat]
      ext <;> simp [tAlphaK7, O7.toK7] <;> norm_num
    have h23_not_dvd : ¬ wbar x y ∣ (2 : O7) ^ 3 := by
      have h2_nd : ¬ wbar x y ∣ (2 : O7) := by
        rintro ⟨c, hc⟩
        have hn := congrArg O7.norm hc
        rw [O7.norm_mul, wbar_norm p x y hxy] at hn
        have h2n : (2 : O7).norm = 4 := by
          have : (2 : O7) = ⟨2, 0⟩ := by
            rw [show (2 : O7) = (1 : O7) + 1 by norm_num]; ext <;> simp
          rw [this]; simp [O7.norm, O7.normZ]
        rw [h2n] at hn
        have hp2d : p ∣ 2 := (hp.dvd_mul.mp ⟨c.norm, by omega⟩).elim id id
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2d)
      intro hd
      have : wbar x y ∣ (2 : O7) * ((2 : O7) * (2 : O7)) := by
        rw [show (2 : O7) ^ 3 = (2 : O7) * ((2 : O7) * (2 : O7)) by ring] at hd
        exact hd
      exact (wbar_dvd_mul p hp2 r2 hr2 x y hxy hwbar_mod this).elim h2_nd
        (fun h => (wbar_dvd_mul p hp2 r2 hr2 x y hxy hwbar_mod h).elim h2_nd h2_nd)
    rw [toZMod2_eq_of_eq p hp2 r2 hr2 x y hxy hwbar_mod htA_pint ⟨6, 3⟩ ((2 : O7) ^ 3) h23_not_dvd ht_eq]
    have h2u : IsUnit ((2 : ZMod (p ^ 2)) ^ 3) :=
      (isUnit_iff_exists_inv.mpr ⟨inv2, h2_inv2⟩).pow 3
    have hinv8 : ((2 : ZMod (p ^ 2)) ^ 3)⁻¹ = inv2 ^ 3 := by
      have hmul : (2 : ZMod (p ^ 2)) ^ 3 * inv2 ^ 3 = 1 := by
        rw [← mul_pow, h2_inv2, one_pow]
      calc ((2 : ZMod (p ^ 2)) ^ 3)⁻¹
          = inv2 ^ 3 * ((2 : ZMod (p ^ 2)) ^ 3 * ((2 : ZMod (p ^ 2)) ^ 3)⁻¹) := by
              rw [← mul_assoc, mul_comm (inv2 ^ 3), hmul, one_mul]
        _ = inv2 ^ 3 := by rw [ZMod.mul_inv_of_unit _ h2u, mul_one]
    simp only [map_pow, map_ofNat, evalO7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Int.cast_ofNat, hinv8, phiR2, tAlpha]
    have : (2 : ZMod (p ^ 2))⁻¹ = inv2 := rfl
    rw [this]
    have h16 : (6 + 3 * ((1 + r2) * inv2)) * inv2 ^ 3 = (15 * inv2 ^ 4 + 3 * inv2 ^ 4 * r2) := by
      calc (6 + 3 * ((1 + r2) * inv2)) * inv2 ^ 3
          = (6 * (2 * inv2) + 3 * (1 + r2) * inv2) * inv2 ^ 3 := by rw [h2_inv2, mul_one]; ring
        _ = 15 * inv2 ^ 4 + 3 * inv2 ^ 4 * r2 := by ring
    exact h16
  -- Evaluate intLegendre h in K7 and transport to ZMod (p^2)!
  have heval_poly : ∀ (Q : Polynomial ℤ),
      ∃ hQ : isPInt x y (Q.eval₂ (Int.castRingHom K7) tAlphaK7),
        toZMod2 p hp2 r2 hr2 x y (Q.eval₂ (Int.castRingHom K7) tAlphaK7) hQ =
          phiR2 p r2 hr2 (Q.eval₂ ((QuadNeg7.toQuad (ZMod (p ^ 2))).comp
            (Int.castRingHom (ZMod (p ^ 2)))) tAlpha) := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add Q1 Q2 ih1 ih2 =>
      obtain ⟨h1, he1⟩ := ih1
      obtain ⟨h2, he2⟩ := ih2
      refine ⟨by rw [Polynomial.eval₂_add]; exact isPInt_add p hp2 r2 hr2 x y hxy hwbar_mod h1 h2, ?_⟩
      simp only [Polynomial.eval₂_add, map_add]
      rw [toZMod2_add p hp2 r2 hr2 x y hxy hwbar_mod h1 h2, he1, he2]
    | monomial k c =>
      have hm_pint : isPInt x y (O7.toK7 (c : O7) * tAlphaK7 ^ k) :=
        isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod (isPInt_of_O7 x y p hxy (c : O7))
          (isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod htA_pint k)
      have heval_eq : (Polynomial.monomial k c).eval₂ (Int.castRingHom K7) tAlphaK7 =
          O7.toK7 (c : O7) * tAlphaK7 ^ k := by
        simp [Polynomial.eval₂_monomial, map_intCast]
      have hm_pint' : isPInt x y ((Polynomial.monomial k c).eval₂ (Int.castRingHom K7) tAlphaK7) :=
        heval_eq.symm ▸ hm_pint
      refine ⟨hm_pint', ?_⟩
      have htz := toZMod2_congr p hp2 r2 hr2 x y hm_pint' hm_pint heval_eq
      rw [htz, toZMod2_mul p hp2 r2 hr2 x y hxy hwbar_mod (isPInt_of_O7 x y p hxy (c : O7))
          (isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod htA_pint k),
        toZMod2_of_O7 p hp2 r2 hr2 x y hxy hwbar_mod, map_intCast,
        toZMod2_pow p hp2 r2 hr2 x y hxy hwbar_mod htA_pint k, htA_zmod]
      simp only [Polynomial.eval₂_monomial, RingHom.comp_apply, Int.coe_castRingHom, map_mul,
        map_pow, phiR2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, QuadNeg7.toQuad_re,
        QuadNeg7.toQuad_im, zero_mul, add_zero]
  obtain ⟨hzK_pint, hzK_mod⟩ := heval_poly (intLegendre h)
  -- Exact identity in K7: (2 : K7)^h * Acoeff h = (-1)^h * suK7^h * (intLegendre h)(tAlphaK7)
  have h2Ah : (2 : K7) ^ h * Acoeff h =
      ((-1 : K7) ^ h * suK7 ^ h) * (intLegendre h).eval₂ (Int.castRingHom K7) tAlphaK7 := by
    have hmap := congrArg (Polynomial.eval₂ (QuadNeg7.toQuad ℚ) (-tAlphaK7)) (map_intLegendre h)
    rw [Polynomial.eval₂_map, Polynomial.smul_eq_C_mul, Polynomial.eval₂_mul,
      Polynomial.eval₂_C] at hmap
    have hcomp_hom : (QuadNeg7.toQuad ℚ).comp (Int.castRingHom ℚ) = Int.castRingHom K7 := by
      ext x <;> simp
    rw [hcomp_hom] at hmap
    have h2pow : QuadNeg7.toQuad ℚ ((2 : ℚ) ^ h) = (2 : K7) ^ h := by
      rw [map_pow, map_ofNat]
    rw [h2pow] at hmap
    have hneg := congrArg (Polynomial.eval₂ (Int.castRingHom K7) tAlphaK7) (intLegendre_comp_neg h)
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_neg, Polynomial.eval₂_X, Polynomial.smul_eq_C_mul,
      Polynomial.eval₂_mul, Polynomial.eval₂_C] at hneg
    simp only [Int.coe_castRingHom, Int.cast_pow, Int.cast_neg, Int.cast_one] at hneg
    rw [hneg] at hmap
    unfold Acoeff
    linear_combination suK7 ^ h * hmap.symm
  -- Apply toZMod2 to h2Ah!
  have h2Ah_zmod : (2 : ZMod (p ^ 2)) ^ h * toZMod2 p hp2 r2 hr2 x y (Acoeff h) hAh_pint =
      ((-1 : ZMod (p ^ 2)) ^ h * toZMod2 p hp2 r2 hr2 x y (suK7 ^ h) hsuh_pint) *
        phiR2 p r2 hr2 z := by
    have hL_pint := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod h2_pint hAh_pint
    have hneg1_pint : isPInt x y ((-1 : K7) ^ h) :=
      isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod (isPInt_neg (isPInt_one x y p hxy)) h
    have hR1_pint := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod hneg1_pint hsuh_pint
    have hR_pint := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod hR1_pint hzK_pint
    have heq : toZMod2 p hp2 r2 hr2 x y _ hL_pint = toZMod2 p hp2 r2 hr2 x y _ hR_pint :=
      toZMod2_congr p hp2 r2 hr2 x y hL_pint hR_pint h2Ah
    rw [toZMod2_mul p hp2 r2 hr2 x y hxy hwbar_mod h2_pint hAh_pint,
      toZMod2_mul p hp2 r2 hr2 x y hxy hwbar_mod hR1_pint hzK_pint,
      toZMod2_mul p hp2 r2 hr2 x y hxy hwbar_mod hneg1_pint hsuh_pint, hzK_mod] at heq
    have h2_val : toZMod2 p hp2 r2 hr2 x y ((2 : K7) ^ h) h2_pint = (2 : ZMod (p ^ 2)) ^ h := by
      have h2o : (2 : K7) ^ h = O7.toK7 ((2 : O7) ^ h) := by rw [map_pow, map_ofNat]
      have h1 := toZMod2_congr p hp2 r2 hr2 x y h2_pint (isPInt_of_O7 x y p hxy ((2 : O7) ^ h)) h2o
      rw [h1, toZMod2_of_O7 p hp2 r2 hr2 x y hxy hwbar_mod, map_pow, map_ofNat]
    have hneg1_val : toZMod2 p hp2 r2 hr2 x y ((-1 : K7) ^ h) hneg1_pint = (-1 : ZMod (p ^ 2)) ^ h := by
      have h1o : (-1 : K7) ^ h = O7.toK7 ((-1 : O7) ^ h) := by rw [map_pow, map_neg, map_one]
      have h1 := toZMod2_congr p hp2 r2 hr2 x y hneg1_pint (isPInt_of_O7 x y p hxy ((-1 : O7) ^ h)) h1o
      rw [h1, toZMod2_of_O7 p hp2 r2 hr2 x y hxy hwbar_mod, map_pow, map_neg, map_one]
    rw [h2_val, hneg1_val] at heq
    exact heq
  -- Cancel unit toZMod2 (suK7^h) using suK7 * piBarO7^2 = 1!
  have hsuh_unit : toZMod2 p hp2 r2 hr2 x y (suK7 ^ h) hsuh_pint *
      (evalO7 p hp2 r2 hr2 (piBarO7 ^ 2)) ^ h = 1 := by
    have hpi_pint : isPInt x y (O7.toK7 (piBarO7 ^ 2) ^ h) :=
      isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod (isPInt_of_O7 x y p hxy (piBarO7 ^ 2)) h
    have hmul_one : suK7 ^ h * O7.toK7 (piBarO7 ^ 2) ^ h = O7.toK7 1 := by
      rw [← mul_pow, suK7_mul_piBar_sq, one_pow, map_one]
    have hm_pint := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod hsuh_pint hpi_pint
    have h1 : toZMod2 p hp2 r2 hr2 x y _ hm_pint = 1 := by
      have h2 := toZMod2_congr p hp2 r2 hr2 x y hm_pint (isPInt_of_O7 x y p hxy 1) hmul_one
      rw [h2, toZMod2_of_O7 p hp2 r2 hr2 x y hxy hwbar_mod, map_one]
    rw [toZMod2_mul p hp2 r2 hr2 x y hxy hwbar_mod hsuh_pint hpi_pint,
      toZMod2_pow p hp2 r2 hr2 x y hxy hwbar_mod (isPInt_of_O7 x y p hxy (piBarO7 ^ 2)) h,
      toZMod2_of_O7 p hp2 r2 hr2 x y hxy hwbar_mod] at h1
    exact h1
  -- Compute (phiR2 p r2 hr2 z)^2 = 4^h * (evalO7 wconj)^2 = 4^h * (4x^2 - 2p)!
  have hphi_z_sq : (phiR2 p r2 hr2 z) ^ 2 =
      (4 : ZMod (p ^ 2)) ^ h * (evalO7 p hp2 r2 hr2 (wconj x y)) ^ 2 := by
    set S := toZMod2 p hp2 r2 hr2 x y (suK7 ^ h) hsuh_pint
    set Si := (evalO7 p hp2 r2 hr2 (piBarO7 ^ 2)) ^ h
    have hSSi : S * Si = 1 := hsuh_unit
    have hrel_sq : S ^ 2 * (phiR2 p r2 hr2 z) ^ 2 =
        S ^ 2 * ((4 : ZMod (p ^ 2)) ^ h * (evalO7 p hp2 r2 hr2 (wconj x y)) ^ 2) := by
      have hneg1_sq : ((-1 : ZMod (p ^ 2)) ^ h) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm h 2, pow_mul]; norm_num
      have h4_eq : ((2 : ZMod (p ^ 2)) ^ h) ^ 2 = (4 : ZMod (p ^ 2)) ^ h := by
        rw [← pow_mul, mul_comm h 2, pow_mul]; norm_num
      rcases hgp_mod2 with hpos | hneg
      · rw [hpos] at hgp_wconj
        have hstep : (-1 : ZMod (p ^ 2)) ^ h * S * phiR2 p r2 hr2 z =
            (2 : ZMod (p ^ 2)) ^ h * (evalO7 p hp2 r2 hr2 (wconj x y) * S) := by
          rw [hgp_wconj, h2Ah_zmod]
        calc S ^ 2 * (phiR2 p r2 hr2 z) ^ 2
            = ((-1 : ZMod (p ^ 2)) ^ h) ^ 2 * S ^ 2 * (phiR2 p r2 hr2 z) ^ 2 := by
                rw [hneg1_sq, one_mul]
          _ = ((-1 : ZMod (p ^ 2)) ^ h * S * phiR2 p r2 hr2 z) ^ 2 := by ring
          _ = ((2 : ZMod (p ^ 2)) ^ h * (evalO7 p hp2 r2 hr2 (wconj x y) * S)) ^ 2 := by
                rw [hstep]
          _ = S ^ 2 * (((2 : ZMod (p ^ 2)) ^ h) ^ 2 * (evalO7 p hp2 r2 hr2 (wconj x y)) ^ 2) := by ring
          _ = S ^ 2 * ((4 : ZMod (p ^ 2)) ^ h * (evalO7 p hp2 r2 hr2 (wconj x y)) ^ 2) := by
                rw [h4_eq]
      · rw [hneg] at hgp_wconj
        have hstep : (-1 : ZMod (p ^ 2)) ^ h * S * phiR2 p r2 hr2 z =
            (2 : ZMod (p ^ 2)) ^ h * (evalO7 p hp2 r2 hr2 (wconj x y) * -S) := by
          rw [hgp_wconj, h2Ah_zmod]
        calc S ^ 2 * (phiR2 p r2 hr2 z) ^ 2
            = ((-1 : ZMod (p ^ 2)) ^ h) ^ 2 * S ^ 2 * (phiR2 p r2 hr2 z) ^ 2 := by
                rw [hneg1_sq, one_mul]
          _ = ((-1 : ZMod (p ^ 2)) ^ h * S * phiR2 p r2 hr2 z) ^ 2 := by ring
          _ = ((2 : ZMod (p ^ 2)) ^ h * (evalO7 p hp2 r2 hr2 (wconj x y) * -S)) ^ 2 := by
                rw [hstep]
          _ = S ^ 2 * (((2 : ZMod (p ^ 2)) ^ h) ^ 2 * (evalO7 p hp2 r2 hr2 (wconj x y)) ^ 2) := by ring
          _ = S ^ 2 * ((4 : ZMod (p ^ 2)) ^ h * (evalO7 p hp2 r2 hr2 (wconj x y)) ^ 2) := by
                rw [h4_eq]
    calc (phiR2 p r2 hr2 z) ^ 2
        = (S * Si) ^ 2 * (phiR2 p r2 hr2 z) ^ 2 := by rw [hSSi, one_pow, one_mul]
      _ = Si ^ 2 * (S ^ 2 * (phiR2 p r2 hr2 z) ^ 2) := by ring
      _ = Si ^ 2 * (S ^ 2 * ((4 : ZMod (p ^ 2)) ^ h * (evalO7 p hp2 r2 hr2 (wconj x y)) ^ 2)) := by
            rw [hrel_sq]
      _ = (S * Si) ^ 2 * ((4 : ZMod (p ^ 2)) ^ h * (evalO7 p hp2 r2 hr2 (wconj x y)) ^ 2) := by ring
      _ = (4 : ZMod (p ^ 2)) ^ h * (evalO7 p hp2 r2 hr2 (wconj x y)) ^ 2 := by
            rw [hSSi, one_pow, one_mul]
  -- Finally: (evalO7 wconj)^2 = (evalO7 wconj)^2 + (evalO7 wbar)^2 = 4x^2 - 2p in ZMod (p^2)!
  have hwconj_sq : (evalO7 p hp2 r2 hr2 (wconj x y)) ^ 2 =
      4 * (x : ZMod (p ^ 2)) ^ 2 - 2 * (p : ZMod (p ^ 2)) := by
    have hwb0 : (evalO7 p hp2 r2 hr2 (wbar x y)) ^ 2 = 0 :=
      evalO7_wbar_sq_eq_zero p hp2 r2 hr2 x y hwbar_mod
    have hwc_val := evalO7_wconj p hp2 r2 hr2 x y
    have hwb_val := evalO7_wbar p hp2 r2 hr2 x y
    have hxy_z : (x : ZMod (p ^ 2)) ^ 2 + 7 * (y : ZMod (p ^ 2)) ^ 2 = (p : ZMod (p ^ 2)) := by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hxy
      push_cast at this; exact this
    rw [hwb_val] at hwb0
    rw [hwc_val]
    linear_combination -hwb0 + 2 * (y : ZMod (p ^ 2)) ^ 2 * hr2 - 2 * hxy_z
  rw [map_mul, ← sq, hphi_z_sq, hwconj_sq]

/-- For every odd split prime $p \neq 7$ (i.e. $(-7/p) = 1$), `sMod p 2 = 0`. -/
lemma sMod_two_eq_zero_of_split (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (hleg : legendreSym p (-7) = 1) : sMod p 2 = 0 := by
  have hp : p.Prime := Fact.out
  set h := p / 2
  set inv2 : ZMod (p ^ 2) := (2 : ZMod (p ^ 2))⁻¹
  set tAlpha : QuadNeg7 (ZMod (p ^ 2)) := ⟨15 * inv2 ^ 4, 3 * inv2 ^ 4⟩
  set z : QuadNeg7 (ZMod (p ^ 2)) :=
    (intLegendre h).eval₂
      ((QuadNeg7.toQuad (ZMod (p ^ 2))).comp (Int.castRingHom (ZMod (p ^ 2)))) tAlpha
  obtain ⟨x, y0, hxy0⟩ := O7.exists_sq_add_seven_sq_eq_prime p hp2 hp7 hleg
  obtain ⟨r2, hr2⟩ := exists_sqrt_neg_seven_zmod_sq p hp2 hp7 hleg
  have h2_inv2 : (2 : ZMod (p ^ 2)) * inv2 = 1 := two_mul_inv_zmod_pow (m := 2) hp hp2
  -- Choose y = ± y0 so that evalO7 r2 (wbar x y) ≡ 0 (mod p)!
  have hchoose : ∃ y : ℤ, x ^ 2 + 7 * y ^ 2 = (p : ℤ) ∧
      ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
        (evalO7 p hp2 r2 hr2 (wbar x y)) = 0 := by
    have hprod : evalO7 p hp2 r2 hr2 (wbar x y0) * evalO7 p hp2 r2 hr2 (wbar x (-y0)) = (p : ZMod (p ^ 2)) := by
      have hneg_w : wbar x (-y0) = wconj x y0 := by
        ext
        · simp [wbar, wconj]; ring
        · simp [wbar, wconj]
      rw [hneg_w, ← map_mul, wbar_mul_wconj p x y0 hxy0, map_natCast]
    have hprod_p := congrArg (ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)) hprod
    rw [map_mul, map_natCast, ZMod.natCast_self] at hprod_p
    rcases mul_eq_zero.mp hprod_p with h1 | h2
    · exact ⟨y0, hxy0, h1⟩
    · exact ⟨-y0, by simpa [neg_sq] using hxy0, h2⟩
  obtain ⟨y, hxy, hwbar_mod⟩ := hchoose
  -- Apply split_prime_legendre_sq to BOTH (x, y, r2) and (x, -y, -r2)!
  have hplus := split_prime_legendre_sq p hp2 r2 hr2 x y hxy hwbar_mod
  have hnr2 : (-r2) ^ 2 = -7 := by rw [neg_sq, hr2]
  have hxy_neg : x ^ 2 + 7 * (-y) ^ 2 = (p : ℤ) := by simpa [neg_sq] using hxy
  have hwbar_neg_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 (-r2) hnr2 (wbar x (-y))) = 0 := by
    have heq : evalO7 p hp2 (-r2) hnr2 (wbar x (-y)) = evalO7 p hp2 r2 hr2 (wbar x y) := by
      rw [evalO7_wbar, evalO7_wbar]; push_cast; ring
    rw [heq]; exact hwbar_mod
  have hminus := split_prime_legendre_sq p hp2 (-r2) hnr2 x (-y) hxy_neg hwbar_neg_mod
  -- Subtract hplus and hminus: 2 * r2 * (z * z).im = 0 in ZMod (p^2)!
  have h2r2_im : 2 * r2 * (z * z).im = 0 := by
    have hdiff : phiR2 p r2 hr2 (z * z) - phiR2 p (-r2) hnr2 (z * z) = 0 := by
      rw [hplus, hminus, sub_self]
    simp only [phiR2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hdiff
    linear_combination hdiff
  -- Both 2 and r2 (since r2^2 = -7 and p ≠ 7) are units in ZMod (p^2)!
  have hr2_unit : IsUnit r2 := by
    rw [isUnit_zmod_sq_iff p r2]
    intro h0
    have hsq := congrArg (ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)) hr2
    rw [map_pow, h0, zero_pow (show 2 ≠ 0 by decide), map_neg, map_ofNat] at hsq
    have h7 : ((7 : ℕ) : ZMod p) = 0 := by simpa using neg_eq_zero.mp hsq.symm
    have hdvd := (ZMod.natCast_eq_zero_iff 7 p).mp h7
    exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hdvd)
  have hzz_im : (z * z).im = 0 := by
    have hr2_inv := ZMod.mul_inv_of_unit r2 hr2_unit
    calc (z * z).im = (2 * inv2) * (r2 * r2⁻¹) * (z * z).im := by rw [h2_inv2, hr2_inv, one_mul, one_mul]
      _ = (inv2 * r2⁻¹) * (2 * r2 * (z * z).im) := by ring
      _ = 0 := by rw [h2r2_im, mul_zero]
  -- Cancel 4^h in sMod_two_eq_clausen_im!
  have hred := sMod_two_eq_clausen_im p hp2
  dsimp only at hred
  have h4s : (4 : ZMod (p ^ 2)) ^ h * sMod p 2 = 0 := by
    rw [hred, hzz_im, mul_zero]
  have h4inv : (inv2 ^ 2) ^ h * (4 : ZMod (p ^ 2)) ^ h = 1 := by
    rw [← mul_pow]
    have h1 : inv2 ^ 2 * (4 : ZMod (p ^ 2)) = 1 := by
      calc inv2 ^ 2 * (4 : ZMod (p ^ 2)) = ((2 : ZMod (p ^ 2)) * inv2) ^ 2 := by ring
        _ = 1 := by rw [h2_inv2, one_pow]
    rw [h1, one_pow]
  calc sMod p 2 = ((inv2 ^ 2) ^ h * (4 : ZMod (p ^ 2)) ^ h) * sMod p 2 := by rw [h4inv, one_mul]
    _ = (inv2 ^ 2) ^ h * ((4 : ZMod (p ^ 2)) ^ h * sMod p 2) := by ring
    _ = 0 := by rw [h4s, mul_zero]

/-- **Main Theorem (OEIS A190969, Zhi-Wei Sun's supercongruence):**
For every odd prime $p$,
$$\sum_{k=0}^{p-1} \frac{a(4k) \binom{2k}{k}^3}{(-4096)^k} \equiv 0 \pmod{p^2}.$$ -/
theorem sum_a190969_mod_sq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    sMod p 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp7 : p = 7
  · subst hp7; exact sMod_seven_two
  · have h7_ne0 : ((-7 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have h7 : ((7 : ℕ) : ZMod p) = 0 := by
        push_cast at h0; exact neg_eq_zero.mp h0
      have hdvd := (ZMod.natCast_eq_zero_iff 7 p).mp h7
      exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hdvd)
    rcases legendreSym.eq_one_or_neg_one p h7_ne0 with h1 | hneg1
    · exact sMod_two_eq_zero_of_split p hp2 hp7 h1
    · exact sMod_two_eq_zero_of_inert p hp2 hp7 hneg1

end A190969Mod
