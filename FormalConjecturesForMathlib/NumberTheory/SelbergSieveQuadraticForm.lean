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
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Selberg Quadratic Sieve Identity and Sifted-Set Upper Bounds

This file proves the algebraic core of Selberg's upper-bound sieve supporting
`FormalConjectures.Wikipedia.HardyLittlewood` (Selberg 1947; Montgomery and Vaughan 1973;
Iwaniec and Kowalski 2004, §6.5):

1. `selberg_quadratic_expansion`: for any finite sample set $A \subseteq \mathbb{N}$, divisor
   support $D \subseteq \mathbb{N}$, and real weights $\lambda : \mathbb{N} \to \mathbb{R}$,
   $$\sum_{n \in A} \left(\sum_{d \in D,\, d \mid n} \lambda_d\right)^2 =
     \sum_{d_1 \in D} \sum_{d_2 \in D} \lambda_{d_1} \lambda_{d_2} \,
       |\{n \in A \mid \operatorname{lcm}(d_1, d_2) \mid n\}|.$$
2. `sifted_card_le_selberg_quadratic`: when $\lambda_1 = 1$ and $1 \in D$, every surviving element
   $n \in A$ with no divisor in $D$ other than $1$ contributes $\lambda_1^2 = 1$ while remaining elements
   contribute squares $\ge 0$, yielding Selberg's unconditional upper bound on the sifted set.
3. `card_Ioc_filter_dvd` and `sifted_Ioc_card_le_selberg_div`: evaluates the congruence counts on a
   shifted interval $(x, x + y]$ explicitly as $\lfloor (x + y) / \operatorname{lcm}(d_1, d_2) \rfloor -
   \lfloor x / \operatorname{lcm}(d_1, d_2) \rfloor$ for positive sieve moduli.
-/

@[expose] public section

namespace SelbergSieveQuadraticForm

open Finset
open scoped BigOperators

/-- Pointwise square expansion of a divisor-sum sieve weight over `D`. -/
theorem sq_sum_divisors_eq (D : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ D with d ∣ n, w d) ^ 2 =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, if Nat.lcm d₁ d₂ ∣ n then w d₁ * w d₂ else 0 := by
  have hFilter : (∑ d ∈ D with d ∣ n, w d) = ∑ d ∈ D, if d ∣ n then w d else 0 := by
    rw [Finset.sum_filter]
  rw [hFilter, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ _ => ?_
  by_cases h1 : d₁ ∣ n <;> by_cases h2 : d₂ ∣ n
  · have hlcm : Nat.lcm d₁ d₂ ∣ n := Nat.lcm_dvd h1 h2
    simp [h1, h2, hlcm]
  · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h2 ((Nat.dvd_lcm_right d₁ d₂).trans h)
    simp [h1, h2, hlcm]
  · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)
    simp [h1, h2, hlcm]
  · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)
    simp [h1, h2, hlcm]

/-- **Selberg's quadratic sieve identity:** summing the squared divisor weight over $n \in A$
diagonalizes into pairwise $\operatorname{lcm}(d_1, d_2)$ congruence counts. -/
theorem selberg_quadratic_expansion (A D : Finset ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ A, (∑ d ∈ D with d ∣ n, w d) ^ 2) =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, w d₁ * w d₂ * ((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
  calc
    (∑ n ∈ A, (∑ d ∈ D with d ∣ n, w d) ^ 2) =
        ∑ n ∈ A, ∑ d₁ ∈ D, ∑ d₂ ∈ D, if Nat.lcm d₁ d₂ ∣ n then w d₁ * w d₂ else 0 :=
      Finset.sum_congr rfl fun n _ => sq_sum_divisors_eq D w n
    _ = ∑ d₁ ∈ D, ∑ n ∈ A, ∑ d₂ ∈ D, if Nat.lcm d₁ d₂ ∣ n then w d₁ * w d₂ else 0 :=
      Finset.sum_comm
    _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ n ∈ A, if Nat.lcm d₁ d₂ ∣ n then w d₁ * w d₂ else 0 := by
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
    _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          w d₁ * w d₂ * ((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Selberg upper-bound sieve inequality:** if $1 \in D$ and $w(1) = 1$, the cardinality of the
sifted set $\{n \in A \mid \forall d \in D, \, d \mid n \to d = 1\}$ is bounded above by Selberg's
quadratic form. -/
theorem sifted_card_le_selberg_quadratic (A D : Finset ℕ) (w : ℕ → ℝ)
    (h1D : 1 ∈ D) (hw1 : w 1 = 1) :
    ((A.filter (fun n => ∀ d ∈ D, d ∣ n → d = 1)).card : ℝ) ≤
      ∑ d₁ ∈ D, ∑ d₂ ∈ D,
        w d₁ * w d₂ * ((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
  rw [← selberg_quadratic_expansion]
  let S := A.filter (fun n => ∀ d ∈ D, d ∣ n → d = 1)
  have hSub : S ⊆ A := Finset.filter_subset _ A
  have hOnS : ∀ n ∈ S, (∑ d ∈ D with d ∣ n, w d) ^ 2 = 1 := by
    intro n hn
    have hnS := (Finset.mem_filter.mp hn).2
    have hF : D.filter (fun d => d ∣ n) = {1} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hdD, hdn⟩ => hnS d hdD hdn, fun hd1 => ⟨hd1 ▸ h1D, hd1 ▸ one_dvd n⟩⟩
    rw [hF, Finset.sum_singleton, hw1, one_pow]
  calc
    (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ n ∈ S, (∑ d ∈ D with d ∣ n, w d) ^ 2 :=
      Finset.sum_congr rfl fun n hn => (hOnS n hn).symm
    _ ≤ ∑ n ∈ A, (∑ d ∈ D with d ∣ n, w d) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => sq_nonneg _

/-- Exact count of multiples of $m > 0$ inside the half-open interval $(x, x + y]$. -/
theorem card_Ioc_filter_dvd (x y : ℕ) {m : ℕ} (hm : 0 < m) :
    ((Finset.Ioc x (x + y)).filter (fun n => m ∣ n)).card = (x + y) / m - x / m := by
  have hbij : ((Finset.Ioc x (x + y)).filter (fun n => m ∣ n)) =
      (Finset.Ico (x / m) ((x + y) / m)).image (fun k => (k + 1) * m) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hxn, hny⟩, q, rfl⟩
      have hq1 : 1 ≤ q := by
        by_contra! hq0
        have : q = 0 := by omega
        subst this
        omega
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, q = k + 1 := ⟨q - 1, (Nat.sub_add_cancel hq1).symm⟩
      refine ⟨k, ⟨?_, ?_⟩, mul_comm (k + 1) m⟩
      · have hlt : x < (k + 1) * m := by rwa [mul_comm]
        have hdiv : x / m < k + 1 := (Nat.div_lt_iff_lt_mul hm).mpr hlt
        omega
      · have hmul : (k + 1) * m ≤ x + y := by rwa [mul_comm]
        have hle : k + 1 ≤ (x + y) / m := (Nat.le_div_iff_mul_le hm).mpr hmul
        omega
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      have hlt : x < (k + 1) * m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
      have hle : (k + 1) * m ≤ x + y := (Nat.le_div_iff_mul_le hm).mp (by omega)
      exact ⟨⟨hlt, hle⟩, k + 1, by ring⟩
  rw [hbij, Finset.card_image_of_injective]
  · exact Nat.card_Ico (x / m) ((x + y) / m)
  · intro a b hab
    have hmul := Nat.eq_of_mul_eq_mul_right hm hab
    omega

/-- Specialization of `sifted_card_le_selberg_quadratic` to $(x, x + y]$ for positive divisor sets
$D \subseteq \mathbb{N}_+$. -/
theorem sifted_Ioc_card_le_selberg_div (x y : ℕ) (D : Finset ℕ) (w : ℕ → ℝ)
    (h1D : 1 ∈ D) (hpos : ∀ d ∈ D, 0 < d) (hw1 : w 1 = 1) :
    (((Finset.Ioc x (x + y)).filter (fun n => ∀ d ∈ D, d ∣ n → d = 1)).card : ℝ) ≤
      ∑ d₁ ∈ D, ∑ d₂ ∈ D,
        w d₁ * w d₂ * (((x + y) / Nat.lcm d₁ d₂ - x / Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
  refine (sifted_card_le_selberg_quadratic (Finset.Ioc x (x + y)) D w h1D hw1).trans_eq ?_
  refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
  have hlcm_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos (hpos d₁ hd₁) (hpos d₂ hd₂)
  rw [card_Ioc_filter_dvd x y hlcm_pos]

end SelbergSieveQuadraticForm
