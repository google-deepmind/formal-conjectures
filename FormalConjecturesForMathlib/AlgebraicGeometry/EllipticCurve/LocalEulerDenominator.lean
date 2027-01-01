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

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local Euler denominators of elliptic curves

We evaluate the local polynomial used in Mathlib's definition of the elliptic L-function and
show that its resulting denominator does not vanish at `s = 1` for finite residue fields.
-/

@[expose] public section

open Polynomial

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)

/-- The denominator of the local Euler factor, evaluated at the inverse residue-field
cardinality raised to the complex argument. -/
noncomputable def localEulerDenominator (s : ℂ) : ℂ :=
  (W.localPolynomial R).eval₂ (Int.castRingHom ℂ)
    (Complex.exp (-(s * Complex.log (Nat.card (IsLocalRing.ResidueField R) : ℂ))))

/-- The denominator of a local Euler factor is entire. -/
theorem localEulerDenominator_analyticAt (s : ℂ) :
    AnalyticAt ℂ (W.localEulerDenominator R) s := by
  classical
  unfold localEulerDenominator localPolynomial
  split_ifs <;> simp <;> fun_prop

/-- At the central point, the local Euler denominator is nonzero when the residue field
is finite. For good reduction its value is the number of points divided by the residue
field cardinality; the point at infinity ensures the numerator is positive. -/
theorem localEulerDenominator_one_ne_zero [Finite (IsLocalRing.ResidueField R)] :
    W.localEulerDenominator R 1 ≠ 0 := by
  classical
  let q := Nat.card (IsLocalRing.ResidueField R)
  let := Fintype.ofFinite (IsLocalRing.ResidueField R)
  have hq : 1 < q := by
    simpa [q, Nat.card_eq_fintype_card] using
      (Fintype.one_lt_card : 1 < Fintype.card (IsLocalRing.ResidueField R))
  have hq₀ : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hq₁ : (q : ℂ) ≠ 1 := by exact_mod_cast (show q ≠ 1 by omega)
  have hq_add : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero q)
  have hexp : Complex.exp (-(1 * Complex.log (q : ℂ))) = (q : ℂ)⁻¹ := by
    rw [one_mul, Complex.exp_neg, Complex.exp_log hq₀]
  let V := (W.minimal R).reduction R
  let : Finite V.toAffine.Point := Finite.of_injective
    (fun P : V.toAffine.Point =>
      match P with
      | .zero => (none : Option (IsLocalRing.ResidueField R × IsLocalRing.ResidueField R))
      | .some x y _ => some (x, y))
    (by intro P Q; cases P <;> cases Q <;> simp_all)
  have hN : (Nat.card V.toAffine.Point : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := V.toAffine.Point)).ne'
  unfold localEulerDenominator localPolynomial
  change eval₂ (Int.castRingHom ℂ)
    (Complex.exp (-(1 * Complex.log (q : ℂ)))) _ ≠ 0
  rw [hexp]
  split_ifs
  · have he : 1 - ((q : ℂ) + 1 - Nat.card V.toAffine.Point) * (q : ℂ)⁻¹ +
          (q : ℂ) * ((q : ℂ)⁻¹)^2 = (Nat.card V.toAffine.Point : ℂ) / q := by
      field_simp
      ring
    simp only [eval₂_sub, eval₂_add, eval₂_one, eval₂_mul, eval₂_natCast, eval₂_X,
      eval₂_pow, map_sub, map_add, map_one, map_natCast]
    change 1 - ((q : ℂ) + 1 - Nat.card V.toAffine.Point) * (q : ℂ)⁻¹ +
      (q : ℂ) * ((q : ℂ)⁻¹)^2 ≠ 0
    rw [he]
    exact div_ne_zero hN hq₀
  · simpa [div_eq_mul_inv, sub_mul, hq₀] using div_ne_zero (sub_ne_zero.mpr hq₁) hq₀
  · simpa [div_eq_mul_inv, add_mul, hq₀] using div_ne_zero hq_add hq₀
  · simp

end WeierstrassCurve
