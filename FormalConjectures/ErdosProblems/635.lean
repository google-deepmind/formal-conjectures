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
# Erdős Problem 635

*References:*
- [erdosproblems.com/635](https://www.erdosproblems.com/635)
- [Gu83] Guy, R., _A Miscellany of Erdős Problems_. Amer. Math. Monthly (1983), 118–120.
- [Ru99] Ruzsa, I., _Erdős and the Integers_. J. Number Theory (1999), 115–163.
- [El79] Elliott, P. D. T. A., _Probabilistic number theory. I_. Springer-Verlag (1979).
- [Discussion](https://www.erdosproblems.com/forum/thread/635)
-/

@[expose] public section

namespace Erdos635

open Finset

/-- No difference of size at least `t` between elements of `A` divides its larger endpoint. -/
def IsAdmissible (t : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, t ≤ b - a → ¬ (b - a) ∣ b

open scoped Classical in
/-- The largest size of an admissible subset of $\{1,\ldots,N\}$. -/
noncomputable def maxCard (t N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).powerset.filter (IsAdmissible t)).sup Finset.card

/-- Every admissible subset has size at most `maxCard`. -/
@[category API, AMS 5 11]
theorem card_le_maxCard {t N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (h : IsAdmissible t A) : A.card ≤ maxCard t N := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hA, h⟩)

/-- The extremal size is bounded by the size of the ambient interval. -/
@[category API, AMS 5 11]
theorem maxCard_le (t N : ℕ) : maxCard t N ≤ N := by
  classical
  apply Finset.sup_le
  intro A hA
  have h := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
  simpa using h

/-- An admissible set for $t=1$ contains at most $\lfloor(N+1)/2\rfloor$ elements. -/
@[category API, AMS 5 11]
theorem card_le_half {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (h : IsAdmissible 1 A) : A.card ≤ (N + 1) / 2 := by
  have hinj : Set.InjOn (fun a : ℕ ↦ (a + 1) / 2) A := by
    intro a ha b hb hab
    dsimp only at hab
    have hab' : a = b ∨ a + 1 = b ∨ b + 1 = a := by omega
    rcases hab' with rfl | hab' | hab'
    · rfl
    · have hh := h a ha b hb (by omega)
      have hdiff : b - a = 1 := by omega
      simp [hdiff] at hh
    · have hh := h b hb a ha (by omega)
      have hdiff : a - b = 1 := by omega
      simp [hdiff] at hh
  have hsub : A.image (fun a ↦ (a + 1) / 2) ⊆ Icc 1 ((N + 1) / 2) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have haN := mem_Icc.mp (hA ha)
    simp only [mem_Icc]
    omega
  calc
    A.card = (A.image (fun a ↦ (a + 1) / 2)).card := (card_image_of_injOn hinj).symm
    _ ≤ (Icc 1 ((N + 1) / 2)).card := card_le_card hsub
    _ = (N + 1) / 2 := by simp

/-- The odd numbers give an admissible set of size $\lfloor(N+1)/2\rfloor$. -/
@[category API, AMS 5 11]
theorem exists_admissible_card_half (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsAdmissible 1 A ∧ A.card = (N + 1) / 2 := by
  refine ⟨(range ((N + 1) / 2)).image (fun k ↦ 2 * k + 1), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    have hk' := mem_range.mp hk
    simp only [mem_Icc]
    omega
  · intro a ha b hb hpos hdiv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    have hdiff : (2 * j + 1) - (2 * i + 1) = 2 * (j - i) := by omega
    have heven : 2 ∣ (2 * j + 1) := dvd_trans (by rw [hdiff]; exact dvd_mul_right _ _) hdiv
    obtain ⟨k, hk⟩ := heven
    omega
  · rw [card_image_of_injective _ (by intro a b hab; dsimp only at hab; omega), card_range]

def erdos_635.parts.i.answer : ℕ+ → ℕ → ℕ := by sorry

/--
Let $t\geq 1$ and $A\subseteq \{1,\ldots,N\}$ be such that whenever $a,b\in A$ with
$b-a\geq t$ we have $b-a\nmid b$. How large can $\lvert A\rvert$ be?
-/
@[question value, category research open, AMS 5 11]
theorem erdos_635.parts.i : (fun (t : ℕ+) (N : ℕ) ↦ maxCard t N) = erdos_635.parts.i.answer := by
  sorry

/--
Is it true that $\lvert A\rvert \leq (\frac{1}{2}+o_t(1))N$?

The second question has been resolved in the affirmative by ChatGPT-5.2 (prompted by Leeham);
Tao has since observed that a positive answer also follows fairly quickly from an inequality
due to Elliott [El79].
-/
@[question, category research solved, AMS 5 11]
theorem erdos_635.parts.ii : ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → IsAdmissible t A →
        (A.card : ℝ) ≤ (1 / 2 + ε) * N := by
  sorry

/--
Erdős observes that when $t=1$ the maximum possible is
$\lvert A\rvert=\lfloor\frac{N+1}{2}\rfloor$, achieved by taking $A$ to be all odd numbers
in $\{1,\ldots,N\}$.
-/
@[category research solved, AMS 5 11]
theorem erdos_635.variants.t_eq_one (N : ℕ) : maxCard 1 N = (N + 1) / 2 := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro A hA
    obtain ⟨hA, h⟩ := Finset.mem_filter.mp hA
    exact card_le_half (Finset.mem_powerset.mp hA) h
  · obtain ⟨A, hA, h, hcard⟩ := exists_admissible_card_half N
    exact hcard ▸ card_le_maxCard hA h

/-- The powers of two with positive odd exponent increase strictly. -/
@[category API, AMS 5 11]
private theorem strictMono_oddExponent : StrictMono (fun k : ℕ => 2 * 4 ^ k) := by
  intro i j hij
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) hij) (by decide)

/-- An odd number greater than one cannot divide a power of two. -/
@[category API, AMS 5 11]
private theorem odd_not_dvd_oddExponent {k d : ℕ} (hd : 2 ≤ d) (ho : d % 2 = 1) :
    ¬ d ∣ 2 * 4 ^ k := by
  have he : 2 * 4 ^ k = 2 ^ (2 * k + 1) := by
    rw [pow_succ', pow_mul]
    rfl
  intro h
  rw [he] at h
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  cases j with
  | zero => simp at hj; omega
  | succ j =>
    rw [pow_succ'] at hj
    omega

/-- Differences between two distinct powers with odd exponents do not divide the larger one. -/
@[category API, AMS 5 11]
private theorem oddExponent_diff_not_dvd {i j : ℕ} (h : 2 ≤ 2 * 4 ^ j - 2 * 4 ^ i) :
    ¬ (2 * 4 ^ j - 2 * 4 ^ i) ∣ 2 * 4 ^ j := by
  have hij : i < j := strictMono_oddExponent.lt_iff_lt.mp (by omega)
  have hpow : 4 ^ (i + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hij
  rw [pow_succ'] at hpow
  have hpos : 0 < 4 ^ i := by positivity
  intro hdiv
  obtain ⟨q, hq⟩ := hdiv
  have hq2 : 2 ≤ q := by
    by_contra! hsmall
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
    · simp at hq
    · simp only [mul_one] at hq
      omega
  have hmul := Nat.mul_le_mul_left (2 * 4 ^ j - 2 * 4 ^ i) hq2
  omega

/-- Odd integers together with odd powers of two give an admissible set at threshold two. -/
@[category API, AMS 5 11]
theorem exists_admissible_two_extra (N M : ℕ)
    (hM : ∀ k < M, 2 * 4 ^ k ≤ N) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsAdmissible 2 A ∧ A.card = (N + 1) / 2 + M := by
  let O := (range ((N + 1) / 2)).image (fun k => 2 * k + 1)
  let P := (range M).image (fun k => 2 * 4 ^ k)
  have hO : ∀ a ∈ O, ∃ k < (N + 1) / 2, a = 2 * k + 1 := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    exact ⟨k, mem_range.mp hk, rfl⟩
  have hP : ∀ a ∈ P, ∃ k < M, a = 2 * 4 ^ k := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    exact ⟨k, mem_range.mp hk, rfl⟩
  refine ⟨O ∪ P, ?_, ?_, ?_⟩
  · intro a ha
    rcases mem_union.mp ha with ho | hp
    · obtain ⟨k, hk, rfl⟩ := hO a ho
      simp only [mem_Icc]
      omega
    · obtain ⟨k, hk, rfl⟩ := hP a hp
      exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), hM k hk⟩
  · intro a ha b hb hd hdiv
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · obtain ⟨i, _, rfl⟩ := hO a ha
      obtain ⟨j, _, rfl⟩ := hO b hb
      have he : 2 ∣ (2 * j + 1) - (2 * i + 1) := ⟨j - i, by omega⟩
      obtain ⟨q, hq⟩ := dvd_trans he hdiv
      omega
    · obtain ⟨i, _, rfl⟩ := hO a ha
      obtain ⟨j, _, rfl⟩ := hP b hb
      exact odd_not_dvd_oddExponent hd (by omega) hdiv
    · obtain ⟨i, _, rfl⟩ := hP a ha
      obtain ⟨j, _, rfl⟩ := hO b hb
      have ha' : (2 * j + 1 - 2 * 4 ^ i) ∣ 2*4^i := by
        have hdiv' := Nat.dvd_sub hdiv (dvd_refl (2 * j + 1 - 2 * 4 ^ i))
        simpa only [show 2 * j + 1 - (2 * j + 1 - 2 * 4 ^ i) = 2 * 4 ^ i by omega] using hdiv'
      exact odd_not_dvd_oddExponent hd (by omega) ha'
    · obtain ⟨i, _, rfl⟩ := hP a ha
      obtain ⟨j, _, rfl⟩ := hP b hb
      exact oddExponent_diff_not_dvd hd hdiv
  · have hdis : Disjoint O P := Finset.disjoint_left.mpr fun x hx hy => by
      obtain ⟨i, _, hi⟩ := hO x hx
      obtain ⟨j, _, hj⟩ := hP x hy
      omega
    rw [card_union_of_disjoint hdis]
    have ho : O.card = (N + 1) / 2 := by
      have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
        intro a b hab
        dsimp only at hab
        omega
      simp only [O, card_image_of_injective _ hinj, card_range]
    have hp : P.card = M := by simp [P, card_image_of_injective _ strictMono_oddExponent.injective]
    rw [ho, hp]

/-- For every $N \ge 2$, the construction gains at least $1+\lfloor\log_4(N/2)\rfloor$
elements over the odd-number bound. -/
@[category API, AMS 5 11]
theorem exists_admissible_two_log (N : ℕ) (hN : 2 ≤ N) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsAdmissible 2 A ∧
      A.card = (N + 1) / 2 + (Nat.log 4 (N / 2) + 1) := by
  apply exists_admissible_two_extra
  intro k hk
  have hpow : 4 ^ k ≤ 4 ^ Nat.log 4 (N / 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlog := Nat.pow_log_le_self 4 (show N / 2 ≠ 0 by omega)
  omega

/--
Erdős observes that when $t=2$ there exists such an $A$ with
$\lvert A\rvert \geq \frac{N}{2}+c\log N$ for some constant $c>0$: take $A$ to be the union
of all odd numbers together with numbers of the shape $2^k$ with $k$ odd.
-/
@[category research solved, AMS 5 11]
theorem erdos_635.variants.logarithmic_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ IsAdmissible 2 A ∧
        (N : ℝ) / 2 + c * Real.log N ≤ A.card := by
  refine ⟨(2 * Real.log 4)⁻¹, by positivity, 2, ?_⟩
  intro N hN
  obtain ⟨A, hA, hadm, hcard⟩ := exists_admissible_two_log N hN
  refine ⟨A, hA, hadm, ?_⟩
  let m := Nat.log 4 (N / 2) + 1
  have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by simp [m])
  have h₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h₂₄ : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hNm : N < 2 * 4 ^ m := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (N / 2)
    change N / 2 < 4 ^ m at h
    omega
  have hlog : Real.log (N : ℝ) ≤ Real.log 2 + (m : ℝ) * Real.log 4 := by
    calc
      _ ≤ Real.log (2 * (4 : ℝ)^m) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast hNm.le
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hmul : Real.log 4 ≤ (m : ℝ) * Real.log 4 := by
    simpa using mul_le_mul_of_nonneg_right hm h₄.le
  have hgain : (2 * Real.log 4)⁻¹ * Real.log (N : ℝ) ≤ (m : ℝ) := by
    rw [mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hhalf : (N : ℝ) / 2 ≤ (((N + 1) / 2 : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by norm_num)).mpr
    have h : N ≤ ((N + 1) / 2) * 2 := by omega
    exact_mod_cast h
  change A.card = (N + 1) / 2 + m at hcard
  rw [hcard, Nat.cast_add]
  linarith

end Erdos635
