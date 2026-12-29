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
# A sufficiency lemma from the first example in Hilbert's 23rd problem

D. Hilbert, Mathematical Problems, trans. M. W. Newson, Bull. Amer. Math. Soc.
8 (1902), 437–479, §23, DOI: 10.1090/S0002-9904-1902-00923-3.
This is a scalar fixed-endpoint calibration criterion, not a formalization
or resolution of the entire historical research programme.
-/

@[expose] public section

open Set MeasureTheory
open scoped Interval

namespace Hilbert23

/--
The exact differential has components (L(t,z,p)-m p) and (m), where
(p) is the slope field and (m) is a supporting slope for (L) in its
third variable. The reference curve is tangent to the field. Every comparison
has the same endpoints and stays in the region where the hypotheses hold.
-/
@[category textbook, AMS 49]
theorem action_le_of_exact_support
    {a b : ℝ} (hab : a ≤ b) {D : Set (ℝ × ℝ)}
    (L : ℝ → ℝ → ℝ → ℝ) (p m Sx Sy : ℝ × ℝ → ℝ) (S : ℝ × ℝ → ℝ)
    (hS : ∀ q ∈ D, HasFDerivAt S
      (Sx q • ContinuousLinearMap.fst ℝ ℝ ℝ +
       Sy q • ContinuousLinearMap.snd ℝ ℝ ℝ) q)
    (hSx : ∀ q ∈ D, Sx q = L q.1 q.2 (p q) - m q * p q)
    (hSy : ∀ q ∈ D, Sy q = m q)
    (hsupport : ∀ q ∈ D, ∀ v, L q.1 q.2 (p q) - m q * p q + m q * v ≤ L q.1 q.2 v)
    (u v du dv : ℝ → ℝ)
    (huD : ∀ t ∈ Icc a b, (t, u t) ∈ D)
    (hvD : ∀ t ∈ Icc a b, (t, v t) ∈ D)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (du t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (dv t) t)
    (htan : ∀ t ∈ Icc a b, du t = p (t, u t))
    (hstart : u a = v a) (hend : u b = v b)
    (hui : IntervalIntegrable (fun t => L t (u t) (du t)) volume a b)
    (hvi : IntervalIntegrable (fun t => L t (v t) (dv t)) volume a b)
    (hci : IntervalIntegrable (fun t => Sx (t, v t) + Sy (t, v t) * dv t) volume a b) :
    (∫ t in a..b, L t (u t) (du t)) ≤ ∫ t in a..b, L t (v t) (dv t) := by
  have chain (w dw : ℝ → ℝ) (hwD : ∀ t ∈ Icc a b, (t, w t) ∈ D)
      (hw : ∀ t ∈ Icc a b, HasDerivAt w (dw t) t) :
      ∀ t ∈ Icc a b, HasDerivAt (fun x => S (x, w x))
        (Sx (t, w t) + Sy (t, w t) * dw t) t := by
    intro t ht
    simpa [Function.comp_def] using (hS _ (hwD t ht)).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hw t ht))
  have hu' : ∀ t ∈ uIcc a b, HasDerivAt (fun x => S (x, u x)) (L t (u t) (du t)) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    convert chain u du huD hu t ht using 1
    rw [hSx _ (huD t ht), hSy _ (huD t ht), htan _ ht, sub_add_cancel]
  have hv' : ∀ t ∈ uIcc a b, HasDerivAt (fun x => S (x, v x))
      (Sx (t, v t) + Sy (t, v t) * dv t) t := by
    rw [uIcc_of_le hab]
    exact chain v dv hvD hv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hu' hui, hstart, hend,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt hv' hci]
  apply intervalIntegral.integral_mono_on hab hci hvi
  intro t ht
  rw [hSx _ (hvD t ht), hSy _ (hvD t ht)]
  exact hsupport _ (hvD t ht) _

end Hilbert23

