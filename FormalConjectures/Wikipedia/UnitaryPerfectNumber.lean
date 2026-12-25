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
# Infinitude of unitary perfect numbers

A positive integer $d$ is a *unitary divisor* of a positive integer $n$ if $d \mid n$ and
$\gcd(d, n / d) = 1$. A positive integer $n$ is called *unitary perfect* if the sum of its
positive unitary divisors equals $2n$ (equivalently, the sum of its proper unitary divisors equals
$n$).

The first five, and only known, unitary perfect numbers are $6$, $60$, $90$, $87360$, and
$146361946186458562560000$. It is an open problem whether there are infinitely many unitary
perfect numbers.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Unitary_perfect_number)
- [OEIS A002827](https://oeis.org/A002827)
- M. V. Subbarao, *Are there an infinity of unitary perfect numbers?*,
  Amer. Math. Monthly 73 (1966), 638.
- C. R. Wall, *The fifth unitary perfect number*, Canad. Math. Bull. 18 (1975), 115–122.
-/

@[expose] public section

namespace UnitaryPerfectNumber

/-- The finite set of positive unitary divisors of a natural number `n`:
all positive divisors `d` of `n` such that `gcd(d, n / d) = 1`. -/
def unitaryDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => Nat.Coprime d (n / d)

/-- The sum of all positive unitary divisors of a natural number `n`, denoted $\sigma^*(n)$. -/
def unitaryDivisorSum (n : ℕ) : ℕ :=
  (unitaryDivisors n).sum id

/-- A positive integer `n` is unitary perfect if the sum of its positive unitary divisors equals
`2 * n` (equivalently, the sum of its proper unitary divisors equals `n`). -/
def IsUnitaryPerfect (n : ℕ) : Prop :=
  0 < n ∧ unitaryDivisorSum n = 2 * n

@[category API, AMS 11]
private lemma unitaryDivisorSum_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    unitaryDivisorSum (p ^ k) = 1 + p ^ k := by
  have hset : unitaryDivisors (p ^ k) = {1, p ^ k} := by
    ext d
    simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, hcop⟩
      rw [Nat.dvd_prime_pow hp] at hd
      rcases hd with ⟨i, hi, rfl⟩
      by_cases hi0 : i = 0
      · left; simp [hi0]
      · right
        by_contra hne
        have hilt : i < k := lt_of_le_of_ne hi (by rintro rfl; exact hne rfl)
        have hdiv : p ^ k / p ^ i = p ^ (k - i) := by
          have heq : p ^ k = p ^ i * p ^ (k - i) := by
            rw [← pow_add]
            congr 1
            omega
          rw [heq, Nat.mul_div_cancel_left _ (pow_pos hp.pos i)]
        rw [hdiv] at hcop
        have hg : p ∣ Nat.gcd (p ^ i) (p ^ (k - i)) :=
          Nat.dvd_gcd (dvd_pow_self p hi0) (dvd_pow_self p (by omega))
        rw [hcop] at hg
        have := Nat.le_of_dvd one_pos hg
        have := hp.two_le
        omega
    · rintro (rfl | rfl)
      · exact ⟨⟨one_dvd _, pow_ne_zero k hp.ne_zero⟩, Nat.coprime_one_left _⟩
      · refine ⟨⟨dvd_rfl, pow_ne_zero k hp.ne_zero⟩, ?_⟩
        rw [Nat.div_self (pow_pos hp.pos k)]
        exact Nat.coprime_one_right _
  have hne : (1 : ℕ) ≠ p ^ k := by
    intro h
    have hd : p ∣ 1 := h ▸ dvd_pow_self p (Nat.ne_of_gt hk)
    have := Nat.le_of_dvd one_pos hd
    have := hp.two_le
    omega
  rw [unitaryDivisorSum, hset, Finset.sum_pair hne]
  rfl

@[category API, AMS 11]
private lemma unitaryDivisorSum_prime {p : ℕ} (hp : p.Prime) :
    unitaryDivisorSum p = 1 + p := by
  simpa using unitaryDivisorSum_prime_pow hp one_pos

@[category API, AMS 11]
private lemma unitaryDivisorSum_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    unitaryDivisorSum (a * b) = unitaryDivisorSum a * unitaryDivisorSum b := by
  by_cases ha : a = 0
  · subst ha; simp [unitaryDivisorSum, unitaryDivisors]
  by_cases hb : b = 0
  · subst hb; simp [unitaryDivisorSum, unitaryDivisors]
  have himg : (unitaryDivisors a ×ˢ unitaryDivisors b).image (fun p => p.1 * p.2) =
      unitaryDivisors (a * b) := by
    ext d
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists,
      unitaryDivisors, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨x, y, ⟨⟨⟨hxa, _⟩, hx_cop⟩, ⟨⟨hyb, _⟩, hy_cop⟩⟩, rfl⟩
      have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos hxa (Nat.pos_of_ne_zero ha)
      have hy_pos : 0 < y := Nat.pos_of_dvd_of_pos hyb (Nat.pos_of_ne_zero hb)
      have hdiv_eq : (a * b) / (x * y) = (a / x) * (b / y) := by
        have ha_eq : a = x * (a / x) := (Nat.mul_div_cancel' hxa).symm
        have hb_eq : b = y * (b / y) := (Nat.mul_div_cancel' hyb).symm
        conv_lhs => rw [ha_eq, hb_eq]
        rw [Nat.mul_mul_mul_comm]
        exact Nat.mul_div_cancel_left _ (Nat.mul_pos hx_pos hy_pos)
      refine ⟨⟨mul_dvd_mul hxa hyb, mul_ne_zero ha hb⟩, ?_⟩
      rw [hdiv_eq]
      have hax : a / x ∣ a := Nat.div_dvd_of_dvd hxa
      have hby : b / y ∣ b := Nat.div_dvd_of_dvd hyb
      have h1 : Nat.Coprime x (b / y) :=
        (hab.coprime_dvd_left hxa).coprime_dvd_right hby
      have h2 : Nat.Coprime y (a / x) :=
        (hab.symm.coprime_dvd_left hyb).coprime_dvd_right hax
      exact (hx_cop.mul_right h1).mul_left (h2.mul_right hy_cop)
    · rintro ⟨⟨hd, _⟩, hcop⟩
      set x := Nat.gcd d a
      set y := Nat.gcd d b
      have hxa : x ∣ a := Nat.gcd_dvd_right d a
      have hxd : x ∣ d := Nat.gcd_dvd_left d a
      have hyb : y ∣ b := Nat.gcd_dvd_right d b
      have hyd : y ∣ d := Nat.gcd_dvd_left d b
      have hd_pos : 0 < d :=
        Nat.pos_of_dvd_of_pos hd (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb))
      have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos hxd hd_pos
      have hy_pos : 0 < y := Nat.pos_of_dvd_of_pos hyd hd_pos
      have hd_eq : d = x * y := by
        apply Nat.dvd_antisymm
        · have hgcd : d ∣ Nat.gcd (d * b) (a * b) := Nat.dvd_gcd (dvd_mul_right d b) hd
          rw [Nat.gcd_mul_right] at hgcd
          change d ∣ x * b at hgcd
          have hdx_eq : x * (d / x) = d := Nat.mul_div_cancel' hxd
          rw [← hdx_eq] at hgcd
          have hdivb : d / x ∣ b := Nat.dvd_of_mul_dvd_mul_left hx_pos hgcd
          have hdivy : d / x ∣ y :=
            Nat.dvd_gcd (Nat.div_dvd_of_dvd hxd) hdivb
          rw [← hdx_eq]
          exact Nat.mul_dvd_mul_left x hdivy
        · have hxy_cop : Nat.Coprime x y :=
            (hab.coprime_dvd_left hxa).coprime_dvd_right hyb
          exact hxy_cop.mul_dvd_of_dvd_of_dvd hxd hyd
      have hdiv_eq : (a * b) / d = (a / x) * (b / y) := by
        have ha_eq : a = x * (a / x) := (Nat.mul_div_cancel' hxa).symm
        have hb_eq : b = y * (b / y) := (Nat.mul_div_cancel' hyb).symm
        rw [hd_eq]
        conv_lhs => rw [ha_eq, hb_eq]
        rw [Nat.mul_mul_mul_comm]
        exact Nat.mul_div_cancel_left _ (Nat.mul_pos hx_pos hy_pos)
      rw [hdiv_eq, hd_eq] at hcop
      refine ⟨x, y, ?_, hd_eq.symm⟩
      exact ⟨⟨⟨hxa, ha⟩,
        (hcop.coprime_dvd_left (dvd_mul_right _ _)).coprime_dvd_right (dvd_mul_right _ _)⟩,
        ⟨⟨hyb, hb⟩,
        (hcop.coprime_dvd_left (dvd_mul_left _ _)).coprime_dvd_right (dvd_mul_left _ _)⟩⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
      ↑(unitaryDivisors a ×ˢ unitaryDivisors b) := by
    rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, unitaryDivisors,
      Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
    have hx₁a : x₁ ∣ a := hp₁.1.1.1
    have hy₁b : y₁ ∣ b := hp₁.2.1.1
    have hx₂a : x₂ ∣ a := hp₂.1.1.1
    have hy₂b : y₂ ∣ b := hp₂.2.1.1
    have hx₁_pos : 0 < x₁ := Nat.pos_of_dvd_of_pos hx₁a (Nat.pos_of_ne_zero ha)
    have hx_eq : x₁ = x₂ := by
      apply Nat.dvd_antisymm
      · have hcop : Nat.Coprime x₁ y₂ := (hab.coprime_dvd_left hx₁a).coprime_dvd_right hy₂b
        have hdvd : x₁ ∣ x₂ * y₂ := by rw [← heq]; exact dvd_mul_right x₁ y₁
        exact hcop.dvd_of_dvd_mul_right hdvd
      · have hcop : Nat.Coprime x₂ y₁ := (hab.coprime_dvd_left hx₂a).coprime_dvd_right hy₁b
        have hdvd : x₂ ∣ x₁ * y₁ := by rw [heq]; exact dvd_mul_right x₂ y₂
        exact hcop.dvd_of_dvd_mul_right hdvd
    subst hx_eq
    have hy_eq : y₁ = y₂ := Nat.eq_of_mul_eq_mul_left hx₁_pos heq
    subst hy_eq
    rfl
  rw [unitaryDivisorSum, unitaryDivisorSum, unitaryDivisorSum, ← himg,
    Finset.sum_image hinj, Finset.sum_product]
  simp only [id_eq]
  exact (Finset.sum_mul_sum _ _ (fun x => x) (fun y => y)).symm

@[category test, AMS 11]
theorem unitaryDivisors_six : unitaryDivisors 6 = {1, 2, 3, 6} := by
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hd, _⟩, -⟩
    have hle : d ≤ 6 := Nat.le_of_dvd (by norm_num) hd
    interval_cases d <;> first | (norm_num; done) | exact absurd hd (by norm_num)
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num [Nat.Coprime]

@[category test, AMS 11]
theorem not_isUnitaryPerfect_zero : ¬ IsUnitaryPerfect 0 := by
  simp [IsUnitaryPerfect]

@[category test, AMS 11]
theorem not_isUnitaryPerfect_one : ¬ IsUnitaryPerfect 1 := by
  rintro ⟨-, h⟩
  have h1 : unitaryDivisors 1 = {1} := by
    ext d
    simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, _⟩; exact Nat.dvd_one.mp hd
    · rintro rfl; exact ⟨⟨dvd_rfl, one_ne_zero⟩, Nat.coprime_one_left 1⟩
  simp [unitaryDivisorSum, h1] at h

@[category test, AMS 11]
theorem isUnitaryPerfect_6 : IsUnitaryPerfect 6 := by
  refine ⟨by norm_num, ?_⟩
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    unitaryDivisorSum_mul_of_coprime (by norm_num [Nat.Coprime]),
    unitaryDivisorSum_prime (by norm_num),
    unitaryDivisorSum_prime (by norm_num)]

@[category test, AMS 11]
theorem isUnitaryPerfect_60 : IsUnitaryPerfect 60 := by
  refine ⟨by norm_num, ?_⟩
  rw [show (60 : ℕ) = 2 ^ 2 * (3 * 5) by norm_num,
    unitaryDivisorSum_mul_of_coprime (by norm_num [Nat.Coprime]),
    unitaryDivisorSum_mul_of_coprime (by norm_num [Nat.Coprime]),
    unitaryDivisorSum_prime_pow (by norm_num) (by norm_num),
    unitaryDivisorSum_prime (by norm_num),
    unitaryDivisorSum_prime (by norm_num)]
  norm_num

@[category test, AMS 11]
theorem isUnitaryPerfect_90 : IsUnitaryPerfect 90 := by
  refine ⟨by norm_num, ?_⟩
  rw [show (90 : ℕ) = 2 * (3 ^ 2 * 5) by norm_num,
    unitaryDivisorSum_mul_of_coprime (by norm_num [Nat.Coprime]),
    unitaryDivisorSum_mul_of_coprime (by norm_num [Nat.Coprime]),
    unitaryDivisorSum_prime (by norm_num),
    unitaryDivisorSum_prime_pow (by norm_num) (by norm_num),
    unitaryDivisorSum_prime (by norm_num)]
  norm_num

@[category test, AMS 11]
theorem isUnitaryPerfect_87360 : IsUnitaryPerfect 87360 := by
  refine ⟨by norm_num, ?_⟩
  rw [show (87360 : ℕ) = 2 ^ 6 * (3 * (5 * (7 * 13))) by norm_num,
    unitaryDivisorSum_mul_of_coprime (by norm_num [Nat.Coprime]),
    unitaryDivisorSum_mul_of_coprime (by norm_num [Nat.Coprime]),
    unitaryDivisorSum_mul_of_coprime (by norm_num [Nat.Coprime]),
    unitaryDivisorSum_mul_of_coprime (by norm_num [Nat.Coprime]),
    unitaryDivisorSum_prime_pow (by norm_num) (by norm_num),
    unitaryDivisorSum_prime (by norm_num),
    unitaryDivisorSum_prime (by norm_num),
    unitaryDivisorSum_prime (by norm_num),
    unitaryDivisorSum_prime (by norm_num)]
  norm_num

@[category test, AMS 11]
theorem not_isUnitaryPerfect_28 : ¬ IsUnitaryPerfect 28 := by
  rintro ⟨-, h⟩
  rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
    unitaryDivisorSum_mul_of_coprime (by norm_num [Nat.Coprime]),
    unitaryDivisorSum_prime_pow (by norm_num) (by norm_num),
    unitaryDivisorSum_prime (by norm_num)] at h
  norm_num at h

/--
Are there infinitely many unitary perfect numbers? Equivalently, is the set of unitary perfect
numbers infinite or finite?

Only five unitary perfect numbers are known: $6$, $60$, $90$, $87360$, and
$146361946186458562560000$.
-/
@[category research open, question, AMS 11]
theorem unitary_perfect_infinite : {n : ℕ | IsUnitaryPerfect n}.Infinite := by
  sorry

end UnitaryPerfectNumber
