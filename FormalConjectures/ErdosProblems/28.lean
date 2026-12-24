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
public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Erdős Problem 28

*Reference:* [erdosproblems.com/28](https://www.erdosproblems.com/28)
-/

@[expose] public section

open Filter Set AdditiveCombinatorics
open scoped Pointwise


namespace Erdos28

/--
If $A ⊆ \mathbb{N}$ is such that $A + A$ contains all but finitely many integers then
 $\limsup 1_A ∗ 1_A(n) = \infty$.
-/
@[category research open, AMS 11]
theorem erdos_28 (A : Set ℕ) (h : (A + A)ᶜ.Finite) :
    limsup (fun (n : ℕ) => (sumRep A n : ℕ∞)) atTop = (⊤ : ℕ∞) := by
  sorry

-- TODO(firsching): add the theorems/conjectures for the comments on the page


open PowerSeries

/-- The indicator power series of `A` over `ZMod 2`. -/
noncomputable def indicatorPS (A : Set ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk (Set.indicatorOne A : ℕ → ZMod 2)
/-- In characteristic two, the Frobenius endomorphism of `ZMod 2` is the identity. -/
lemma frobenius_zmod2 : frobenius (ZMod 2) 2 = RingHom.id (ZMod 2) := by
  ext x
  fin_cases x <;> simp
/-- In `ZMod 2`, squaring the indicator power series is the two-fold expansion: only even
powers occur. -/
lemma indicatorPS_sq (A : Set ℕ) :
    indicatorPS A * indicatorPS A = PowerSeries.expand 2 (by norm_num) (indicatorPS A) := by
  have h := PowerSeries.map_frobenius_expand (p := 2) (hp := by norm_num)
    (f := indicatorPS A) (R := ZMod 2)
  rw [frobenius_zmod2] at h
  simpa [pow_two] using h.symm
/-- All odd coefficients of the square vanish in characteristic two. -/
lemma coeff_indicatorPS_sq_odd (A : Set ℕ) {n : ℕ} (hn : Odd n) :
    (indicatorPS A * indicatorPS A).coeff n = 0 := by
  rw [indicatorPS_sq, PowerSeries.coeff_expand]
  have hnd : ¬ (2 ∣ n) := by
    intro h
    obtain ⟨k, hk⟩ := h
    obtain ⟨j, hj⟩ := hn
    omega
  rw [if_neg hnd]
/-- The coefficients of the indicator power series are the indicator values. -/
lemma coeff_indicatorPS (A : Set ℕ) (n : ℕ) :
    (indicatorPS A).coeff n = (Set.indicatorOne A n : ZMod 2) := by
  simp [indicatorPS]
/-- Coefficient `2m` of the square is coefficient `m` of the series (characteristic two). -/
lemma coeff_indicatorPS_sq_two_mul (A : Set ℕ) (m : ℕ) :
    (indicatorPS A * indicatorPS A).coeff (2 * m) = (indicatorPS A).coeff m := by
  rw [indicatorPS_sq, PowerSeries.coeff_expand]
  simp
/-- The square of the indicator power series is the generating function of `sumRep A`. -/
lemma coeff_indicatorPS_sq_eq_sumRep (A : Set ℕ) (n : ℕ) :
    (indicatorPS A * indicatorPS A).coeff n = (sumRep A n : ZMod 2) := by
  classical
  simp [indicatorPS, AdditiveCombinatorics.sumRep, AdditiveCombinatorics.sumConv,
    PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Set.indicatorOne, Set.indicator]
/--
Dirac's (1951) partial result towards the Erdős–Turán conjecture: if $A$ is an asymptotic
basis of order 2, then its representation function $r_A(n)$ is not eventually constant.

Proof in `ZMod 2[[X]]`: for $f=\sum_{a\in A}X^a$ we have $f^2=\sum_n r_A(n)X^n$ and, by
Frobenius, $f^2$ has only even powers. If $r_A(n)=c$ eventually, odd $n$ force $c$ even;
then all coefficients of $f$ eventually vanish, so $A$ is finite and $A+A$ is not cofinite.
-/
@[category research solved, AMS 11]
theorem erdos_28.variants.eventually_constant (A : Set ℕ) (h : (A + A)ᶜ.Finite) :
    ¬ ∃ c : ℕ, ∀ᶠ n in atTop, sumRep A n = c := by
  rintro ⟨c, hc⟩
  rw [Filter.eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  by_cases hev : Even c
  · obtain ⟨k, hk⟩ := hev
    have hzero : ∀ m ≥ N, (indicatorPS A).coeff m = 0 := by
      intro m hm
      have h1 : sumRep A (2 * m) = c := hN (2 * m) (by omega)
      have h3 : (indicatorPS A).coeff m = (indicatorPS A * indicatorPS A).coeff (2 * m) :=
        (coeff_indicatorPS_sq_two_mul A m).symm
      rw [h3, coeff_indicatorPS_sq_eq_sumRep, h1, hk]
      push_cast
      exact CharTwo.add_self_eq_zero _
    have hnotA : ∀ m ≥ N, m ∉ A := by
      intro m hm hmem
      have hz := hzero m hm
      rw [coeff_indicatorPS] at hz
      have h1 : (Set.indicatorOne A m : ZMod 2) = 1 := by
        rw [Set.indicatorOne]
        exact Set.indicator_of_mem hmem _
      rw [h1] at hz
      exact one_ne_zero hz
    have hAsub : A ⊆ Set.Iio N := by
      intro x hx
      by_contra hxn
      exact hnotA x (not_lt.mp hxn) hx
    have hAf : A.Finite := (Set.finite_Iio N).subset hAsub
    have hbound : ∀ x ∈ A, x < N := fun x hx => hAsub hx
    have hsumsub : A + A ⊆ Set.Iio (2 * N) := by
      rintro x ⟨a, ha, b, hb, rfl⟩
      have ha' := hbound a ha
      have hb' := hbound b hb
      simp
      omega
    obtain ⟨K, hK⟩ := h.exists_le
    let n := max K (2 * N) + 1
    have hnc : n ∉ (A + A)ᶜ := by
      intro hn
      have hle := hK n hn
      have : 2 * N < n := by omega
      omega
    have hnmem : n ∈ A + A := by
      by_contra hnmem
      exact hnc (by simpa using hnmem)
    have hlt : n < 2 * N := hsumsub hnmem
    omega
  · have hodd : Odd c := Nat.not_even_iff_odd.mp hev
    obtain ⟨k, hk⟩ := hodd
    let n := 2 * max N k + 1
    have hnN : N ≤ n := by omega
    have hpar : sumRep A n = c := hN n hnN
    have hoddn : Odd n := ⟨max N k, by omega⟩
    have h0 := coeff_indicatorPS_sq_odd A hoddn
    rw [coeff_indicatorPS_sq_eq_sumRep, hpar, hk] at h0
    push_cast at h0
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2] at h0
    simp at h0
end Erdos28
