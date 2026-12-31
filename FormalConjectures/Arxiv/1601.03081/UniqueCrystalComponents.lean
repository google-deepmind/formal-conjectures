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

/-!
# Unique Crystal Components

*Reference:* [arxiv/1601.03081](https://arxiv.org/abs/1601.03081)
**The Biharmonic mean**
by *Marco Abrate, Stefano Barbero, Umberto Cerruti, Nadir Murru*
-/

@[expose] public section

namespace Arxiv.«1601.03081»

/--
An odd number $n$ is called a crystal if $n = ab$, with $a, b > 1$
and $B(a, b) ∈ ℕ$, where $B(a, b) := ((a + b)^2 + (a b + 1)^2) / (2 (a + 1) (b + 1))$.
-/
def IsCrystalWithComponents (n a b : ℕ) : Prop :=
  Odd n ∧ 1 < a ∧ 1 < b ∧ n = a * b ∧ 2 * (a + 1) * (b + 1) ∣ (a + b)^2 + (a * b + 1)^2

@[category test, AMS 11]
theorem isCrystalWithComponents_35_5_7 : IsCrystalWithComponents 35 5 7 := by
  norm_num [IsCrystalWithComponents]

/-- The $B \iff P$ divisibility equivalence from Proposition 1. Oddness of $a$ suffices. -/
@[category API, AMS 11]
theorem biharmonic_dvd_iff_product (a b : ℕ) (ha : Odd a) :
    2 * (a + 1) * (b + 1) ∣ (a + b)^2 + (a * b + 1)^2 ↔
      (a + 1) * (b + 1) ∣ (a + b) * (a * b + 1) := by
  obtain ⟨k, hk⟩ := ha
  have hden : 2 * (a + 1) * (b + 1) ∣ ((a + 1) * (b + 1))^2 := by
    refine ⟨(k + 1) * (b + 1), ?_⟩
    rw [hk]
    ring
  have hid : (a + b)^2 + (a * b + 1)^2 + 2 * ((a + b) * (a * b + 1)) =
      ((a + 1) * (b + 1))^2 := by ring
  have hd : 2 * (a + 1) * (b + 1) ∣
      (a + b)^2 + (a * b + 1)^2 + 2 * ((a + b) * (a * b + 1)) := hid ▸ hden
  calc
    _ ↔ 2 * (a + 1) * (b + 1) ∣ 2 * ((a + b) * (a * b + 1)) :=
      ⟨fun h => (Nat.dvd_add_iff_right h).mpr hd,
        fun h => (Nat.dvd_add_iff_left h).mpr hd⟩
    _ ↔ _ := by rw [Nat.mul_assoc, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]

/-- The $P \iff Q$ divisibility equivalence from Proposition 1. -/
@[category API, AMS 11]
theorem product_dvd_iff_sum_sq (a b : ℕ) :
    (a + 1) * (b + 1) ∣ (a + b) * (a * b + 1) ↔
      (a + 1) * (b + 1) ∣ (a + b)^2 := by
  have hd : (a + 1) * (b + 1) ∣ (a + b)^2 + (a + b) * (a * b + 1) := by
    have hid : (a + b)^2 + (a + b) * (a * b + 1) =
        (a + b) * ((a + 1) * (b + 1)) := by ring
    rw [hid]
    exact dvd_mul_left _ _
  exact ⟨fun h => (Nat.dvd_add_iff_left h).mpr hd,
    fun h => (Nat.dvd_add_iff_right h).mpr hd⟩

/-- The $P \iff F$ divisibility equivalence from Proposition 1. -/
@[category API, AMS 11]
theorem product_dvd_iff_mul_sq (a b : ℕ) :
    (a + 1) * (b + 1) ∣ (a + b) * (a * b + 1) ↔
      (a + 1) * (b + 1) ∣ (a * b + 1)^2 := by
  have hd : (a + 1) * (b + 1) ∣ (a * b + 1)^2 + (a + b) * (a * b + 1) := by
    have hid : (a * b + 1)^2 + (a + b) * (a * b + 1) =
        (a * b + 1) * ((a + 1) * (b + 1)) := by ring
    rw [hid]
    exact dvd_mul_left _ _
  exact ⟨fun h => (Nat.dvd_add_iff_left h).mpr hd,
    fun h => (Nat.dvd_add_iff_right h).mpr hd⟩

/-- Crystal components satisfy the equivalent $P$ divisibility condition of Proposition 1. -/
@[category API, AMS 11]
theorem isCrystalWithComponents_iff_product_dvd (n a b : ℕ) :
    IsCrystalWithComponents n a b ↔
      Odd n ∧ 1 < a ∧ 1 < b ∧ n = a * b ∧
        (a + 1) * (b + 1) ∣ (a + b) * (a * b + 1) := by
  unfold IsCrystalWithComponents
  refine and_congr_right fun hn => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine and_congr_right fun hab => ?_
  exact biharmonic_dvd_iff_product a b (Nat.Odd.of_mul_left (hab ▸ hn))

/-- Crystal components satisfy the equivalent $Q$ divisibility condition of Proposition 1. -/
@[category API, AMS 11]
theorem isCrystalWithComponents_iff_sum_sq_dvd (n a b : ℕ) :
    IsCrystalWithComponents n a b ↔
      Odd n ∧ 1 < a ∧ 1 < b ∧ n = a * b ∧ (a + 1) * (b + 1) ∣ (a + b)^2 := by
  rw [isCrystalWithComponents_iff_product_dvd, product_dvd_iff_sum_sq]

/-- Crystal components satisfy the equivalent $F$ divisibility condition of Proposition 1. -/
@[category API, AMS 11]
theorem isCrystalWithComponents_iff_mul_sq_dvd (n a b : ℕ) :
    IsCrystalWithComponents n a b ↔
      Odd n ∧ 1 < a ∧ 1 < b ∧ n = a * b ∧ (a + 1) * (b + 1) ∣ (a * b + 1)^2 := by
  rw [isCrystalWithComponents_iff_product_dvd, product_dvd_iff_mul_sq]

/-- Symmetry of crystal components. -/
@[category API, AMS 11]
theorem isCrystalWithComponents_symm {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    IsCrystalWithComponents n b a := by
  rcases h with ⟨hn, ha, hb, hnab, hdvd⟩
  refine ⟨hn, hb, ha, by rw [hnab, mul_comm], ?_⟩
  have h1 : 2 * (b + 1) * (a + 1) = 2 * (a + 1) * (b + 1) := by ring
  have h2 : (b + a) ^ 2 + (b * a + 1) ^ 2 = (a + b) ^ 2 + (a * b + 1) ^ 2 := by ring
  rw [h1, h2]
  exact hdvd

/-- The biharmonic ratio $k = (a + b)^2 / ((a + 1)(b + 1))$ of a crystal pair $(a, b)$. -/
def crystalRatio (a b : ℕ) : ℕ :=
  (a + b) ^ 2 / ((a + 1) * (b + 1))

/-- Symmetry of `crystalRatio`. -/
@[category API, AMS 11]
theorem crystalRatio_symm (a b : ℕ) : crystalRatio a b = crystalRatio b a := by
  unfold crystalRatio
  have h1 : (a + b) ^ 2 = (b + a) ^ 2 := by ring
  have h2 : (a + 1) * (b + 1) = (b + 1) * (a + 1) := by ring
  rw [h1, h2]

/-- For a crystal $(n, a, b)$, `crystalRatio a b` satisfies $k (a + 1)(b + 1) = (a + b)^2$. -/
@[category API, AMS 11]
theorem crystalRatio_mul_eq {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    crystalRatio a b * ((a + 1) * (b + 1)) = (a + b) ^ 2 := by
  have hd := ((isCrystalWithComponents_iff_sum_sq_dvd n a b).mp h).2.2.2.2
  rw [crystalRatio, Nat.div_mul_cancel hd]

/-- The Vieta recurrence $u_0(k) = 1$, $u_1(k) = k$,
$u_{m+2}(k) = (k - 2) u_{m+1}(k) + 2 - u_m(k)$ characterizing crystal half-components
$u = (a + 1) / 2$ (Section 3 of [arXiv:1601.03081]). -/
def vietaU (k : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => (k : ℤ)
  | m + 2 => ((k : ℤ) - 2) * vietaU k (m + 1) + 2 - vietaU k m

/-- Companion generalized Pell sequence $(x_j, y_j)$ solving $X^2 - k X Y + k Y^2 = 1$. -/
def pellPair (k : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | j + 1 =>
    let p := pellPair k j
    let x' := (k : ℤ) * p.2 - p.1
    (x', x' - p.2)

/-- Every term of `pellPair k` and its Vieta-jumped companion satisfy $X^2 - k X Y + k Y^2 = 1$. -/
@[category API, AMS 11]
theorem pellPair_eq (k j : ℕ) :
    let p := pellPair k j
    p.1 ^ 2 - (k : ℤ) * p.1 * p.2 + (k : ℤ) * p.2 ^ 2 = 1 ∧
    ((k : ℤ) * p.2 - p.1) ^ 2 - (k : ℤ) * ((k : ℤ) * p.2 - p.1) * p.2 +
      (k : ℤ) * p.2 ^ 2 = 1 := by
  induction j with
  | zero =>
    simp only [pellPair]
    constructor <;> ring
  | succ j ih =>
    rcases ih with ⟨h1, h2⟩
    set x := (pellPair k j).1
    set y := (pellPair k j).2
    have hstep1 : ((k : ℤ) * y - x) ^ 2 -
        (k : ℤ) * ((k : ℤ) * y - x) * (((k : ℤ) * y - x) - y) +
        (k : ℤ) * (((k : ℤ) * y - x) - y) ^ 2 = 1 := by
      have hid : ((k : ℤ) * y - x) ^ 2 -
          (k : ℤ) * ((k : ℤ) * y - x) * (((k : ℤ) * y - x) - y) +
          (k : ℤ) * (((k : ℤ) * y - x) - y) ^ 2 =
          ((k : ℤ) * y - x) ^ 2 - (k : ℤ) * ((k : ℤ) * y - x) * y + (k : ℤ) * y ^ 2 := by ring
      rw [hid]; exact h2
    have hstep2 : ((k : ℤ) * (((k : ℤ) * y - x) - y) - ((k : ℤ) * y - x)) ^ 2 -
        (k : ℤ) * ((k : ℤ) * (((k : ℤ) * y - x) - y) - ((k : ℤ) * y - x)) *
          (((k : ℤ) * y - x) - y) +
        (k : ℤ) * (((k : ℤ) * y - x) - y) ^ 2 = 1 := by
      have hid : ((k : ℤ) * (((k : ℤ) * y - x) - y) - ((k : ℤ) * y - x)) ^ 2 -
          (k : ℤ) * ((k : ℤ) * (((k : ℤ) * y - x) - y) - ((k : ℤ) * y - x)) *
            (((k : ℤ) * y - x) - y) +
          (k : ℤ) * (((k : ℤ) * y - x) - y) ^ 2 =
          ((k : ℤ) * y - x) ^ 2 -
            (k : ℤ) * ((k : ℤ) * y - x) * (((k : ℤ) * y - x) - y) +
          (k : ℤ) * (((k : ℤ) * y - x) - y) ^ 2 := by ring
      rw [hid]; exact hstep1
    exact ⟨hstep1, hstep2⟩

/-- Even-indexed terms of `vietaU k` are squares $x_j^2$, and odd-indexed terms are $k y_j^2$. -/
@[category API, AMS 11]
theorem vietaU_eq_pell (k j : ℕ) :
    vietaU k (2 * j) = (pellPair k j).1 ^ 2 ∧
    vietaU k (2 * j + 1) = (k : ℤ) * (pellPair k j).2 ^ 2 := by
  induction j with
  | zero => simp [vietaU, pellPair]
  | succ j ih =>
    rcases ih with ⟨he, ho⟩
    have hp := (pellPair_eq k j).1
    have hp2 := (pellPair_eq k j).2
    set x := (pellPair k j).1
    set y := (pellPair k j).2
    have h2 : vietaU k (2 * (j + 1)) = ((k : ℤ) * y - x) ^ 2 := by
      have hidx : 2 * (j + 1) = (2 * j) + 2 := by omega
      rw [hidx, vietaU, ho, he]
      nlinarith [hp]
    have h3 : vietaU k (2 * (j + 1) + 1) = (k : ℤ) * (((k : ℤ) * y - x) - y) ^ 2 := by
      have hidx : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      have hidx2 : (2 * j + 1) + 1 = 2 * (j + 1) := by omega
      rw [hidx, vietaU, hidx2, h2, ho]
      nlinarith [hp2]
    exact ⟨h2, h3⟩

/-- Monotonicity invariants of `pellPair k` for $k \ge 4$. -/
@[category API, AMS 11]
theorem pellPair_mono_of_four_le {k : ℕ} (hk : 4 ≤ k) (j : ℕ) :
    1 ≤ (pellPair k j).1 ∧ 1 ≤ (pellPair k j).2 ∧
    (pellPair k j).1 < (k : ℤ) * (pellPair k j).2 - (pellPair k j).1 ∧
    (pellPair k j).2 < ((k : ℤ) * (pellPair k j).2 - (pellPair k j).1) - (pellPair k j).2 ∧
    (pellPair k j).1 ^ 2 < (k : ℤ) * (pellPair k j).2 ^ 2 ∧
    (k : ℤ) * (pellPair k j).2 ^ 2 < ((k : ℤ) * (pellPair k j).2 - (pellPair k j).1) ^ 2 := by
  have hkZ : (4 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  induction j with
  | zero =>
    simp only [pellPair]
    refine ⟨by omega, by omega, by omega, by omega, by nlinarith, by nlinarith⟩
  | succ j ih =>
    rcases ih with ⟨hx1, hy1, hxx, hyy, hsq1, hsq2⟩
    set x := (pellPair k j).1
    set y := (pellPair k j).2
    set x' := (k : ℤ) * y - x
    set y' := x' - y
    have hx'1 : 1 ≤ x' := by omega
    have hy'1 : 1 ≤ y' := by omega
    have hky : x' < (k : ℤ) * y' - x' := by nlinarith
    have hy'lt : y' < ((k : ℤ) * y' - x') - y' := by nlinarith
    have hsq1' : x' ^ 2 < (k : ℤ) * y' ^ 2 := by
      have hp' : x' ^ 2 - (k : ℤ) * x' * y' + (k : ℤ) * y' ^ 2 = 1 := (pellPair_eq k (j + 1)).1
      nlinarith
    have hsq2' : (k : ℤ) * y' ^ 2 < ((k : ℤ) * y' - x') ^ 2 := by
      have hp' : ((k : ℤ) * y' - x') ^ 2 - (k : ℤ) * ((k : ℤ) * y' - x') * y' +
          (k : ℤ) * y' ^ 2 = 1 := (pellPair_eq k (j + 1)).2
      nlinarith
    exact ⟨hx'1, hy'1, hky, hy'lt, hsq1', hsq2'⟩

/-- For $k \ge 4$, the Vieta chain `vietaU k` is strictly increasing. -/
@[category API, AMS 11]
theorem vietaU_strictMono_of_four_le {k : ℕ} (hk : 4 ≤ k) : StrictMono (vietaU k) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 := vietaU_eq_pell k j
    have h2 : j + j = 2 * j := by omega
    rw [h2, h1.1, h1.2]
    exact (pellPair_mono_of_four_le hk j).2.2.2.2.1
  · have h1 := vietaU_eq_pell k j
    have h2 := vietaU_eq_pell k (j + 1)
    have hidx : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    rw [hidx, h1.2, h2.1]
    exact (pellPair_mono_of_four_le hk j).2.2.2.2.2

/-- Consecutive terms of `vietaU k` satisfy $(u_m + u_{m+1} - 1)^2 = k u_m u_{m+1}$. -/
@[category API, AMS 11]
theorem vietaU_eq_pair_law (k m : ℕ) :
    (vietaU k m + vietaU k (m + 1) - 1) ^ 2 = (k : ℤ) * vietaU k m * vietaU k (m + 1) := by
  induction m with
  | zero => simp [vietaU]; ring
  | succ m ih =>
    rw [vietaU]
    set u := vietaU k m
    set v := vietaU k (m + 1)
    set w := ((k : ℤ) - 2) * v + 2 - u
    have hid : (v + w - 1) ^ 2 - (k : ℤ) * v * w = (u + v - 1) ^ 2 - (k : ℤ) * u * v := by
      dsimp [w]; ring
    linarith

/-- Vieta descent: every integer solution $1 \le u < v$ to $(u + v - 1)^2 = k u v$
with $k \ge 3$ lies on the unique chain `vietaU k`. -/
@[category API, AMS 11]
theorem vieta_descent (k : ℕ) (hk : 3 ≤ k) :
    ∀ s : ℕ, ∀ u v : ℕ, u + v = s → 1 ≤ u → u < v →
      ((u : ℤ) + (v : ℤ) - 1) ^ 2 = (k : ℤ) * (u : ℤ) * (v : ℤ) →
      ∃ m : ℕ, (k = 3 → m ≤ 1) ∧ (u : ℤ) = vietaU k m ∧ (v : ℤ) = vietaU k (m + 1) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro u v hs hu huv heq
    by_cases hu1 : u = 1
    · subst hu1
      have hvk : (v : ℤ) = (k : ℤ) := by
        have h1 : (v : ℤ) ^ 2 = (k : ℤ) * (v : ℤ) := by simpa using heq
        have hv0 : (v : ℤ) ≠ 0 := by omega
        exact mul_right_cancel₀ hv0 (by nlinarith)
      exact ⟨0, fun _ => by omega, by simp [vietaU], by simpa [vietaU] using hvk⟩
    · have hu2 : 2 ≤ u := by omega
      set u'Z : ℤ := ((k : ℤ) - 2) * (u : ℤ) + 2 - (v : ℤ)
      have hmul : u'Z * (v : ℤ) = ((u : ℤ) - 1) ^ 2 := by dsimp [u'Z]; nlinarith
      have hu'pos : 0 < u'Z := by
        have hvpos : (0 : ℤ) < (v : ℤ) := by omega
        have hsqpos : (0 : ℤ) < ((u : ℤ) - 1) ^ 2 := by nlinarith
        nlinarith
      have hu'lt : u'Z < (u : ℤ) := by
        have h1 : ((u : ℤ) - 1) ^ 2 < (u : ℤ) * (v : ℤ) := by nlinarith
        nlinarith
      lift u'Z to ℕ using le_of_lt hu'pos with u' hu'eq
      have hu'1 : 1 ≤ u' := by omega
      have hu'u : u' < u := by omega
      have hsum_lt : u' + u < s := by omega
      have heq' : ((u' : ℤ) + (u : ℤ) - 1) ^ 2 = (k : ℤ) * (u' : ℤ) * (u : ℤ) := by
        have hvpos : (0 : ℤ) < (v : ℤ) := by omega
        have hv0 : (v : ℤ) ^ 2 ≠ 0 := by positivity
        have h1 : (((u' : ℤ) + (u : ℤ) - 1) * (v : ℤ)) ^ 2 =
            ((k : ℤ) * (u' : ℤ) * (u : ℤ)) * (v : ℤ) ^ 2 := by
          have h2 : ((u' : ℤ) + (u : ℤ) - 1) * (v : ℤ) =
              ((u : ℤ) - 1) * ((u : ℤ) + (v : ℤ) - 1) := by nlinarith [hmul]
          rw [h2]
          calc
            (((u : ℤ) - 1) * ((u : ℤ) + (v : ℤ) - 1)) ^ 2
                = ((u : ℤ) - 1) ^ 2 * ((u : ℤ) + (v : ℤ) - 1) ^ 2 := by ring
            _ = ((u' : ℤ) * (v : ℤ)) * ((k : ℤ) * (u : ℤ) * (v : ℤ)) := by rw [← hmul, heq]
            _ = ((k : ℤ) * (u' : ℤ) * (u : ℤ)) * (v : ℤ) ^ 2 := by ring
        have h3 : ((u' : ℤ) + (u : ℤ) - 1) ^ 2 * (v : ℤ) ^ 2 =
            ((k : ℤ) * (u' : ℤ) * (u : ℤ)) * (v : ℤ) ^ 2 := by
          linarith [show (((u' : ℤ) + (u : ℤ) - 1) * (v : ℤ)) ^ 2 =
            ((u' : ℤ) + (u : ℤ) - 1) ^ 2 * (v : ℤ) ^ 2 by ring]
        exact mul_right_cancel₀ hv0 h3
      obtain ⟨m, hm3, hm_u', hm_u⟩ := ih (u' + u) hsum_lt u' u rfl hu'1 hu'u heq'
      have hv_eq : (v : ℤ) = vietaU k (m + 2) := by rw [vietaU, ← hm_u, ← hm_u']; omega
      by_cases hk3 : k = 3
      · subst hk3
        have hmle := hm3 rfl
        have hm0 : m = 0 := by
          by_contra hne
          have hm1 : m = 1 := by omega
          subst hm1
          have hv3 : (v : ℤ) = 3 := by rw [hv_eq]; simp [vietaU]
          have hu4 : (u : ℤ) = 4 := by rw [hm_u]; simp [vietaU]
          omega
        subst hm0
        exact ⟨1, fun _ => le_rfl, hm_u, hv_eq⟩
      · exact ⟨m + 1, fun h => absurd h hk3, hm_u, hv_eq⟩

/-- Reduced half-coordinates $u = (a + 1)/2$, $v = (b + 1)/2$, and ratio $k \ge 3$
for a crystal $(n, a, b)$ with $a \le b$. -/
@[category API, AMS 11]
theorem reduced_coords_of_crystal {n a b : ℕ} (h : IsCrystalWithComponents n a b) (hle : a ≤ b) :
    ∃ u v k : ℕ, 2 ≤ u ∧ u < v ∧ 3 ≤ k ∧
      a + 1 = 2 * u ∧ b + 1 = 2 * v ∧ k = crystalRatio a b ∧
      ((u : ℤ) + (v : ℤ) - 1) ^ 2 = (k : ℤ) * (u : ℤ) * (v : ℤ) := by
  have hQ := (isCrystalWithComponents_iff_sum_sq_dvd n a b).mp h
  rcases hQ with ⟨hn, ha1, hb1, hnab, hdvd⟩
  obtain ⟨r, hr⟩ := Nat.Odd.of_mul_left (hnab ▸ hn)
  obtain ⟨s, hs⟩ := Nat.Odd.of_mul_right (hnab ▸ hn)
  set u := r + 1
  set v := s + 1
  have ha2u : a + 1 = 2 * u := by omega
  have hb2v : b + 1 = 2 * v := by omega
  have hu2 : 2 ≤ u := by omega
  have hv2 : 2 ≤ v := by omega
  have hkmul : crystalRatio a b * ((a + 1) * (b + 1)) = (a + b) ^ 2 := crystalRatio_mul_eq h
  set k := crystalRatio a b
  have heqN : (u + v - 1) ^ 2 = k * u * v := by
    have h4 : 4 * (u + v - 1) ^ 2 = 4 * (k * u * v) := by
      have hab2 : a + b = 2 * (u + v - 1) := by omega
      have hLHS : (a + b) ^ 2 = 4 * (u + v - 1) ^ 2 := by rw [hab2]; ring
      have hRHS : k * ((a + 1) * (b + 1)) = 4 * (k * u * v) := by rw [ha2u, hb2v]; ring
      linarith
    omega
  have heqZ : ((u : ℤ) + (v : ℤ) - 1) ^ 2 = (k : ℤ) * (u : ℤ) * (v : ℤ) := by
    have hsub : ((u + v - 1 : ℕ) : ℤ) = (u : ℤ) + (v : ℤ) - 1 := by omega
    have hcast : ((u + v - 1 : ℕ) : ℤ) ^ 2 = (k : ℤ) * (u : ℤ) * (v : ℤ) := by
      exact_mod_cast heqN
    rwa [hsub] at hcast
  have huv_ne : u ≠ v := by
    intro hequv
    rw [← hequv] at heqN
    have h1 : u ∣ (2 * u - 1) ^ 2 := ⟨k * u, by
      have : u + u - 1 = 2 * u - 1 := by omega
      rw [← this, heqN]; ring⟩
    have hcop : Nat.Coprime u (2 * u - 1) := by
      have h3 : (2 * u - 1) + 1 = 2 * u := by omega
      refine Nat.coprime_of_dvd fun p hp hpu hp2 => ?_
      have hp2u : p ∣ 2 * u := dvd_mul_of_dvd_right hpu 2
      exact hp.not_dvd_one ((Nat.dvd_add_right hp2).mp (h3 ▸ hp2u))
    have hu_dvd1 : u ∣ 1 := (hcop.pow_right 2).dvd_of_dvd_mul_right (by simpa using h1)
    have : u = 1 := Nat.eq_one_of_dvd_one hu_dvd1
    omega
  have huv : u < v := by omega
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk_le2 : k ≤ 2 := by omega
    interval_cases k <;> nlinarith
  exact ⟨u, v, k, hu2, huv, hk3, ha2u, hb2v, rfl, heqZ⟩

/-- Recurrent-sequence characterization of crystals (Section 3 of [arXiv:1601.03081]):
a triple $(n, a, b)$ with $a \le b$ is a crystal iff $a = 2 u_m(k) - 1$, $b = 2 u_{m+1}(k) - 1$,
and $n = ab$ for some $k \ge 3$ and $m \ge 1$ (with $m = 1$ when $k = 3$). -/
@[category textbook, AMS 11]
theorem isCrystalWithComponents_iff_exists_vietaChain (n a b : ℕ) (hle : a ≤ b) :
    IsCrystalWithComponents n a b ↔
      ∃ k m : ℕ, 3 ≤ k ∧ 1 ≤ m ∧ (k = 3 → m = 1) ∧
        (a : ℤ) = 2 * vietaU k m - 1 ∧
        (b : ℤ) = 2 * vietaU k (m + 1) - 1 ∧
        n = a * b := by
  constructor
  · intro h
    obtain ⟨u, v, k, hu2, huv, hk3, ha2u, hb2v, -, heqZ⟩ := reduced_coords_of_crystal h hle
    obtain ⟨m, hm3, hmu, hmv⟩ := vieta_descent k hk3 (u + v) u v rfl (by omega) huv heqZ
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this; simp [vietaU] at hmu; omega
    refine ⟨k, m, hk3, hm1, fun hk => by have := hm3 hk; omega, ?_, ?_, h.2.2.2.1⟩ <;> omega
  · rintro ⟨k, m, hk3, hm1, hm3, ha, hb, hnab⟩
    rw [isCrystalWithComponents_iff_sum_sq_dvd]
    have hlaw := vietaU_eq_pair_law k m
    have hu_ge2 : 2 ≤ vietaU k m := by
      by_cases hk3' : k = 3
      · subst hk3'; rw [hm3 rfl]; simp [vietaU]
      · have hlt : vietaU k 0 < vietaU k m := vietaU_strictMono_of_four_le (by omega) (by omega)
        simp only [vietaU] at hlt; omega
    have hv_ge2 : 2 ≤ vietaU k (m + 1) := by
      by_cases hk3' : k = 3
      · subst hk3'; rw [hm3 rfl]; simp [vietaU]
      · have hlt : vietaU k 0 < vietaU k (m + 1) :=
          vietaU_strictMono_of_four_le (by omega) (by omega)
        simp only [vietaU] at hlt; omega
    have haOdd : Odd a := ⟨(vietaU k m - 1).toNat, by omega⟩
    have hbOdd : Odd b := ⟨(vietaU k (m + 1) - 1).toNat, by omega⟩
    have hdvd : (a + 1) * (b + 1) ∣ (a + b) ^ 2 := by
      refine ⟨k, ?_⟩
      have hZ : ((a : ℤ) + (b : ℤ)) ^ 2 = ((a : ℤ) + 1) * ((b : ℤ) + 1) * (k : ℤ) := by
        rw [ha, hb]
        have h1 : (2 * vietaU k m - 1 + (2 * vietaU k (m + 1) - 1)) ^ 2 =
            4 * (vietaU k m + vietaU k (m + 1) - 1) ^ 2 := by ring
        rw [h1, hlaw]; ring
      exact_mod_cast hZ
    exact ⟨hnab ▸ haOdd.mul hbOdd, by omega, by omega, hnab, hdvd⟩

/-- Generalized Pell parametrization of crystals: every crystal pair $\{a, b\}$ has the form
$\{2 X^2 - 1, 2 k Y^2 - 1\}$ with $X^2 - k X Y + k Y^2 = 1$, $X \ge 2$, $Y \ge 1$, $k \ge 3$. -/
@[category API, AMS 11]
theorem exists_pell_of_isCrystalWithComponents {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    ∃ (k : ℕ) (X Y : ℕ), 3 ≤ k ∧ 2 ≤ X ∧ 1 ≤ Y ∧
      ((X : ℤ) ^ 2 - (k : ℤ) * (X : ℤ) * (Y : ℤ) + (k : ℤ) * (Y : ℤ) ^ 2 = 1) ∧
      ((a = 2 * X ^ 2 - 1 ∧ b = 2 * k * Y ^ 2 - 1) ∨
       (b = 2 * X ^ 2 - 1 ∧ a = 2 * k * Y ^ 2 - 1)) := by
  wlog hle : a ≤ b generalizing a b
  · obtain ⟨k, X, Y, hk, hX, hY, hpell, hdisj⟩ :=
      this (isCrystalWithComponents_symm h) (le_of_not_ge hle)
    exact ⟨k, X, Y, hk, hX, hY, hpell, hdisj.symm⟩
  obtain ⟨k, m, hk3, hm1, hm3, ha, hb, -⟩ :=
    (isCrystalWithComponents_iff_exists_vietaChain n a b hle).mp h
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h2j : j + j = 2 * j := by omega
    rw [h2j] at ha hb hm1 hm3
    have hvp := vietaU_eq_pell k j
    have hp := (pellPair_eq k j).1
    have hj1 : 1 ≤ j := by omega
    have hk4 : 4 ≤ k := by
      by_contra hlt
      have hk3' : k = 3 := by omega
      have := hm3 hk3'; omega
    have hmono := pellPair_mono_of_four_le hk4 j
    have hx_ge2 : 2 ≤ (pellPair k j).1 := by
      have hx_sq : 2 ≤ (pellPair k j).1 ^ 2 := by
        rw [← hvp.1]
        have hlt : vietaU k 0 < vietaU k (2 * j) := vietaU_strictMono_of_four_le hk4 (by omega)
        simp only [vietaU] at hlt; omega
      nlinarith [hmono.1]
    set X := (pellPair k j).1.toNat
    set Y := (pellPair k j).2.toNat
    have hXZ : (X : ℤ) = (pellPair k j).1 := Int.toNat_of_nonneg (by linarith [hmono.1])
    have hYZ : (Y : ℤ) = (pellPair k j).2 := Int.toNat_of_nonneg (by linarith [hmono.2.1])
    refine ⟨k, X, Y, hk3, by omega, by omega, ?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [hXZ, hYZ]; exact hp
    · rw [hvp.1, ← hXZ] at ha
      have hpos : 1 ≤ 2 * X ^ 2 := by nlinarith
      have hZ : (a : ℤ) = ((2 * X ^ 2 - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hpos]; push_cast; linarith
      exact_mod_cast hZ
    · rw [hvp.2, ← hYZ] at hb
      have hpos : 1 ≤ 2 * k * Y ^ 2 := by nlinarith
      have hZ : (b : ℤ) = ((2 * k * Y ^ 2 - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hpos]; push_cast; linarith
      exact_mod_cast hZ
  · have hvp := vietaU_eq_pell k j
    have hvp1 := vietaU_eq_pell k (j + 1)
    have hp2 := (pellPair_eq k j).2
    have hidx : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    rw [hidx] at hb
    set x' := (k : ℤ) * (pellPair k j).2 - (pellPair k j).1
    set y := (pellPair k j).2
    have hx'eq : vietaU k (2 * (j + 1)) = x' ^ 2 := hvp1.1
    have hy1 : 1 ≤ y := by
      by_cases hk3' : k = 3
      · subst hk3'
        have hj0 : j = 0 := by have := hm3 rfl; omega
        subst hj0; simp [y, pellPair]
      · have hk4 : 4 ≤ k := by omega
        exact (pellPair_mono_of_four_le hk4 j).2.1
    have hx'2 : 2 ≤ x' := by
      by_cases hk3' : k = 3
      · subst hk3'
        have hj0 : j = 0 := by have := hm3 rfl; omega
        subst hj0; simp [x', pellPair]
      · have hk4 : 4 ≤ k := by omega
        have hmono := pellPair_mono_of_four_le hk4 j
        linarith [hmono.1, hmono.2.2.1]
    set X := x'.toNat
    set Y := y.toNat
    have hXZ : (X : ℤ) = x' := Int.toNat_of_nonneg (by omega)
    have hYZ : (Y : ℤ) = y := Int.toNat_of_nonneg (by omega)
    refine ⟨k, X, Y, hk3, by omega, by omega, ?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [hXZ, hYZ]; exact hp2
    · rw [hx'eq, ← hXZ] at hb
      have hpos : 1 ≤ 2 * X ^ 2 := by nlinarith
      have hZ : (b : ℤ) = ((2 * X ^ 2 - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hpos]; push_cast; linarith
      exact_mod_cast hZ
    · rw [hvp.2, ← hYZ] at ha
      have hpos : 1 ≤ 2 * k * Y ^ 2 := by nlinarith
      have hZ : (a : ℤ) = ((2 * k * Y ^ 2 - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hpos]; push_cast; linarith
      exact_mod_cast hZ

/-- Modulo any divisor $p \mid k$, the Vieta chain alternates $u_{2j} \equiv 1$ and
$u_{2j+1} \equiv 0 \pmod p$. -/
@[category API, AMS 11]
theorem vietaU_mod_of_dvd {k p : ℕ} (hp : p ∣ k) (j : ℕ) :
    vietaU k (2 * j) ≡ 1 [ZMOD (p : ℤ)] ∧ vietaU k (2 * j + 1) ≡ 0 [ZMOD (p : ℤ)] := by
  have hk0 : (k : ℤ) ≡ 0 [ZMOD (p : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]; exact_mod_cast hp
  induction j with
  | zero => simpa [vietaU] using hk0
  | succ j ih =>
    rcases ih with ⟨he, ho⟩
    have h2 : vietaU k (2 * (j + 1)) ≡ 1 [ZMOD (p : ℤ)] := by
      have hidx : 2 * (j + 1) = (2 * j) + 2 := by omega
      rw [hidx, vietaU]
      simpa using ((hk0.sub_right 2).mul ho).add_right 2 |>.sub he
    have h3 : vietaU k (2 * (j + 1) + 1) ≡ 0 [ZMOD (p : ℤ)] := by
      have hidx : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      have hidx2 : (2 * j + 1) + 1 = 2 * (j + 1) := by omega
      rw [hidx, vietaU, hidx2]
      simpa using ((hk0.sub_right 2).mul h2).add_right 2 |>.sub ho
    exact ⟨h2, h3⟩

/-- Every crystal factorization $n = ab$ has coprime components $\gcd(a, b) = 1$. -/
@[category textbook, AMS 11]
theorem coprime_of_isCrystalWithComponents {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    Nat.Coprime a b := by
  wlog hle : a ≤ b generalizing a b
  · exact (this (isCrystalWithComponents_symm h) (le_of_not_ge hle)).symm
  obtain ⟨k, m, hk3, hm1, hm3, ha, hb, hnab⟩ :=
    (isCrystalWithComponents_iff_exists_vietaChain n a b hle).mp h
  refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
  have hp_ne2 : p ≠ 2 := by
    intro hp2; subst hp2
    have h1 := Nat.odd_iff.mp (Nat.Odd.of_mul_left (hnab ▸ h.1))
    have h2 := Nat.dvd_iff_mod_eq_zero.mp hpa
    omega
  have hkmul : crystalRatio a b * ((a + 1) * (b + 1)) = (a + b) ^ 2 := crystalRatio_mul_eq h
  have hkeq : crystalRatio a b = k := by
    have hlaw := vietaU_eq_pair_law k m
    have hZ : ((a : ℤ) + (b : ℤ)) ^ 2 = (k : ℤ) * (((a : ℤ) + 1) * ((b : ℤ) + 1)) := by
      rw [ha, hb]
      have h1 : (2 * vietaU k m - 1 + (2 * vietaU k (m + 1) - 1)) ^ 2 =
          4 * (vietaU k m + vietaU k (m + 1) - 1) ^ 2 := by ring
      rw [h1, hlaw]; ring
    have hN : (a + b) ^ 2 = k * ((a + 1) * (b + 1)) := by exact_mod_cast hZ
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (hkmul.trans hN)
  have hpk : p ∣ k := by
    have hsum : p ∣ (a + b) ^ 2 := dvd_pow (dvd_add hpa hpb) (by decide)
    rw [← hkmul, hkeq] at hsum
    have hna1 : ¬ p ∣ (a + 1) := fun h1 => hp.not_dvd_one ((Nat.dvd_add_right hpa).mp h1)
    have hnb1 : ¬ p ∣ (b + 1) := fun h1 => hp.not_dvd_one ((Nat.dvd_add_right hpb).mp h1)
    rcases hp.dvd_mul.mp hsum with h1 | h2
    · exact h1
    · rcases hp.dvd_mul.mp h2 with h2a | h2b
      · exact absurd h2a hna1
      · exact absurd h2b hnb1
  have hpaZ : (a : ℤ) ≡ 0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hpa)
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h2j : j + j = 2 * j := by omega
    rw [h2j] at ha
    have ha1 : (a : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
      rw [ha]; simpa using ((vietaU_mod_of_dvd hpk j).1.mul_left 2).sub_right 1
    have hp1 : (p : ℤ) ∣ 1 := by simpa using (hpaZ.symm.trans ha1).symm.dvd
    exact hp.not_dvd_one (by exact_mod_cast hp1)
  · have ha1 : (a : ℤ) ≡ -1 [ZMOD (p : ℤ)] := by
      rw [ha]; simpa using ((vietaU_mod_of_dvd hpk j).2.mul_left 2).sub_right 1
    have hp1 : (p : ℤ) ∣ 1 := by simpa using (hpaZ.symm.trans ha1).dvd
    exact hp.not_dvd_one (by exact_mod_cast hp1)

/-- Every prime divisor $p$ of $2 X^2 - 1$ satisfies $p \equiv \pm 1 \pmod 8$. -/
@[category API, AMS 11]
theorem prime_mod_eight_of_dvd_two_mul_sq_sub_one {p X : ℕ} (hp : p.Prime) (hX : 1 ≤ X)
    (hd : p ∣ 2 * X ^ 2 - 1) : p % 8 = 1 ∨ p % 8 = 7 := by
  have hp2 : p ≠ 2 := by
    intro h2; subst h2
    have : 1 ≤ 2 * X ^ 2 := by nlinarith
    have := Nat.dvd_iff_mod_eq_zero.mp hd
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (2 : ZMod p) := by
    refine ⟨(2 * X : ZMod p), ?_⟩
    have h1 : (2 * X ^ 2 - 1 : ℕ) + 1 = 2 * X ^ 2 := by
      have : 1 ≤ 2 * X ^ 2 := by nlinarith
      omega
    have hz : ((2 * X ^ 2 - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have h2 : (2 * (X : ZMod p) ^ 2 : ZMod p) = 1 := by
      have hcast : (((2 * X ^ 2 - 1 : ℕ) + 1 : ℕ) : ZMod p) = ((2 * X ^ 2 : ℕ) : ZMod p) := by
        rw [h1]
      push_cast at hcast
      rw [hz, zero_add] at hcast
      exact hcast.symm
    calc
      (2 : ZMod p) = 2 * (2 * (X : ZMod p) ^ 2) := by rw [h2, mul_one]
      _ = (2 * (X : ZMod p)) * (2 * (X : ZMod p)) := by ring
  exact (ZMod.exists_sq_eq_two_iff hp2).mp hsq

/-- Every crystal $n$ has at least one prime factor $p \equiv 1$ or $7 \pmod 8$. -/
@[category textbook, AMS 11]
theorem exists_prime_mod_eight_of_isCrystalWithComponents {n a b : ℕ}
    (h : IsCrystalWithComponents n a b) :
    ∃ p ∈ n.primeFactors, p % 8 = 1 ∨ p % 8 = 7 := by
  obtain ⟨k, X, Y, hk, hX, hY, hpell, hdisj⟩ := exists_pell_of_isCrystalWithComponents h
  have ha0 : a ≠ 0 := by have := h.2.1; omega
  have hb0 : b ≠ 0 := by have := h.2.2.1; omega
  rcases hdisj with ⟨haEq, -⟩ | ⟨hbEq, -⟩
  · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr h.2.1
    refine ⟨p, ?_, prime_mod_eight_of_dvd_two_mul_sq_sub_one (Nat.prime_of_mem_primeFactors hp)
      (by omega) (haEq ▸ Nat.dvd_of_mem_primeFactors hp)⟩
    rw [h.2.2.2.1, Nat.primeFactors_mul ha0 hb0]
    exact Finset.mem_union_left _ hp
  · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr h.2.2.1
    refine ⟨p, ?_, prime_mod_eight_of_dvd_two_mul_sq_sub_one (Nat.prime_of_mem_primeFactors hp)
      (by omega) (hbEq ▸ Nat.dvd_of_mem_primeFactors hp)⟩
    rw [h.2.2.2.1, Nat.primeFactors_mul ha0 hb0]
    exact Finset.mem_union_right _ hp

/--
If $n = ab$ is a crystal, then there are no other pairs of
positive integers $c, d > 1$, different from the couple $a, b$, such that $n = cd$ and
$B(c, d) ∈ ℕ$, i.e., the components of the crystals are unique.
-/
@[category research open, AMS 11 26]
theorem crystals_components_unique (n a b c d : ℕ)
    (hab : IsCrystalWithComponents n a b) (hcd : IsCrystalWithComponents n c d) :
    ({a, b} : Finset ℕ) = {c, d} := by
  sorry

/-- Two crystal factorizations of the same $n$ with equal biharmonic ratio $k$ must coincide. -/
@[category textbook, AMS 11]
theorem crystals_components_unique.variants.same_ratio (n a b c d : ℕ)
    (hab : IsCrystalWithComponents n a b) (hcd : IsCrystalWithComponents n c d)
    (hratio : crystalRatio a b = crystalRatio c d) :
    ({a, b} : Finset ℕ) = {c, d} := by
  wlog hle1 : a ≤ b generalizing a b
  · have h := this b a (isCrystalWithComponents_symm hab) (by rw [crystalRatio_symm]; exact hratio)
      (le_of_not_ge hle1)
    simpa [Finset.pair_comm] using h
  wlog hle2 : c ≤ d generalizing c d
  · have h := this d c (isCrystalWithComponents_symm hcd)
      (by rw [crystalRatio_symm d c]; exact hratio) (le_of_not_ge hle2)
    simpa [Finset.pair_comm] using h
  obtain ⟨u1, v1, k1, hu1, huv1, hk1, ha1, hb1, hk1_eq, heq1⟩ :=
    reduced_coords_of_crystal hab hle1
  obtain ⟨u2, v2, k2, hu2, huv2, hk2, hc2, hd2, hk2_eq, heq2⟩ :=
    reduced_coords_of_crystal hcd hle2
  have hk_eq : k1 = k2 := by rw [hk1_eq, hk2_eq, hratio]
  subst hk_eq
  obtain ⟨m1, hm1_3, hmu1, hmv1⟩ := vieta_descent k1 hk1 (u1 + v1) u1 v1 rfl (by omega) huv1 heq1
  obtain ⟨m2, hm2_3, hmu2, hmv2⟩ := vieta_descent k1 hk1 (u2 + v2) u2 v2 rfl (by omega) huv2 heq2
  have hm1_pos : 1 ≤ m1 := by
    by_contra h0; have hm0 : m1 = 0 := by omega
    rw [hm0] at hmu1; simp [vietaU] at hmu1; omega
  have hm2_pos : 1 ≤ m2 := by
    by_contra h0; have hm0 : m2 = 0 := by omega
    rw [hm0] at hmu2; simp [vietaU] at hmu2; omega
  have hm_eq : m1 = m2 := by
    by_cases hk3 : k1 = 3
    · have := hm1_3 hk3; have := hm2_3 hk3; omega
    · have hmono := vietaU_strictMono_of_four_le (k := k1) (by omega)
      have hprod_eq : a * b = c * d := hab.2.2.2.1.symm.trans hcd.2.2.2.1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hu_lt : (u1 : ℤ) < (u2 : ℤ) := by rw [hmu1, hmu2]; exact hmono hlt
        have hv_lt : (v1 : ℤ) < (v2 : ℤ) := by rw [hmv1, hmv2]; exact hmono (by omega)
        have : a * b < c * d := Nat.mul_lt_mul'' (by omega) (by omega)
        omega
      · have hu_lt : (u2 : ℤ) < (u1 : ℤ) := by rw [hmu1, hmu2]; exact hmono hgt
        have hv_lt : (v2 : ℤ) < (v1 : ℤ) := by rw [hmv1, hmv2]; exact hmono (by omega)
        have : c * d < a * b := Nat.mul_lt_mul'' (by omega) (by omega)
        omega
  subst hm_eq
  have hac : a = c := by omega
  have hbd : b = d := by omega
  rw [hac, hbd]

/-- Any crystal with minimal biharmonic ratio $k = 3$ is $n = 35$ with unique components $\{5, 7\}$. -/
@[category textbook, AMS 11]
theorem crystals_components_unique.variants.ratio_three (n a b c d : ℕ)
    (hab : IsCrystalWithComponents n a b) (hcd : IsCrystalWithComponents n c d)
    (hk3 : crystalRatio a b = 3) :
    ({a, b} : Finset ℕ) = {c, d} := by
  wlog hle1 : a ≤ b generalizing a b
  · have h := this b a (isCrystalWithComponents_symm hab) (by rw [crystalRatio_symm]; exact hk3)
      (le_of_not_ge hle1)
    simpa [Finset.pair_comm] using h
  obtain ⟨u1, v1, k1, hu1, huv1, -, ha1, hb1, hk1_eq, heq1⟩ :=
    reduced_coords_of_crystal hab hle1
  have hk1 : k1 = 3 := hk1_eq.trans hk3
  subst hk1
  obtain ⟨m1, hm3, hmu1, hmv1⟩ := vieta_descent 3 le_rfl (u1 + v1) u1 v1 rfl (by omega) huv1 heq1
  have hm1 : m1 = 1 := by
    have h0 : m1 ≠ 0 := by intro h; subst h; simp [vietaU] at hmu1; omega
    have := hm3 rfl; omega
  subst hm1
  have hu3 : u1 = 3 := by simp [vietaU] at hmu1; omega
  have hv4 : v1 = 4 := by simp [vietaU] at hmv1; omega
  have ha5 : a = 5 := by omega
  have hb7 : b = 7 := by omega
  have hcd35 : c * d = 35 := hcd.2.2.2.1.symm.trans (by rw [hab.2.2.2.1, ha5, hb7])
  have hc1 : 1 < c := hcd.2.1
  have hd1 : 1 < d := hcd.2.2.1
  have hc_le : c ≤ 35 := by nlinarith
  have hpair : (c = 5 ∧ d = 7) ∨ (c = 7 ∧ d = 5) := by interval_cases c <;> omega
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ha5, hb7]
  · rw [ha5, hb7, Finset.pair_comm]

/-- Coprime factorizations of $n$ with identical prime-factor sets on one side must coincide. -/
@[category API, AMS 11]
theorem eq_of_primeFactors_eq_of_coprime {n a b c d : ℕ}
    (hnab : n = a * b) (hncd : n = c * d)
    (hcop1 : Nat.Coprime a b) (hcop2 : Nat.Coprime c d)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hpf : a.primeFactors = c.primeFactors) : a = c ∧ b = d := by
  have hfac_ac : a.factorization = c.factorization := by
    ext p
    by_cases hp : p ∈ a.primeFactors
    · have hp_c : p ∈ c.primeFactors := hpf ▸ hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpb : ¬ p ∣ b := fun h =>
        hprime.not_dvd_one (hcop1.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
      have hpd : ¬ p ∣ d := fun h =>
        hprime.not_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp_c) h)
      have h1 : n.factorization p = a.factorization p := by
        rw [hnab, Nat.factorization_mul ha0 hb0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpb, add_zero]
      have h2 : n.factorization p = c.factorization p := by
        rw [hncd, Nat.factorization_mul hc0 hd0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpd, add_zero]
      exact h1.symm.trans h2
    · have hp_c : p ∉ c.primeFactors := hpf ▸ hp
      have h1 : a.factorization p = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      have h2 : c.factorization p = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact h1.trans h2.symm
  have hac : a = c := Nat.eq_of_factorization_eq ha0 hc0 (fun p => congrArg (fun f => f p) hfac_ac)
  have hbd : b = d := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0) (by rw [← hnab, hncd, hac])
  exact ⟨hac, hbd⟩

/-- Every crystal $n$ with at most two distinct prime factors ($n = p^r q^s$) has unique
crystal components. -/
@[category textbook, AMS 11]
theorem crystals_components_unique.variants.card_primeFactors_le_two (n a b c d : ℕ)
    (hab : IsCrystalWithComponents n a b) (hcd : IsCrystalWithComponents n c d)
    (hω : n.primeFactors.card ≤ 2) :
    ({a, b} : Finset ℕ) = {c, d} := by
  have hcop1 := coprime_of_isCrystalWithComponents hab
  have hcop2 := coprime_of_isCrystalWithComponents hcd
  have ha0 : a ≠ 0 := by have := hab.2.1; omega
  have hb0 : b ≠ 0 := by have := hab.2.2.1; omega
  have hc0 : c ≠ 0 := by have := hcd.2.1; omega
  have hd0 : d ≠ 0 := by have := hcd.2.2.1; omega
  have hnab : n = a * b := hab.2.2.2.1
  have hncd : n = c * d := hcd.2.2.2.1
  have hpa_ne : a.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hab.2.1
  have hpb_ne : b.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hab.2.2.1
  have hpc_ne : c.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hcd.2.1
  have hpd_ne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hcd.2.2.1
  have hunion1 : n.primeFactors = a.primeFactors ∪ b.primeFactors := by
    rw [hnab, Nat.primeFactors_mul ha0 hb0]
  have hunion2 : n.primeFactors = c.primeFactors ∪ d.primeFactors := by
    rw [hncd, Nat.primeFactors_mul hc0 hd0]
  have hcard1 : a.primeFactors.card + b.primeFactors.card = n.primeFactors.card := by
    rw [hunion1, Finset.card_union_of_disjoint hcop1.disjoint_primeFactors]
  have hcard2 : c.primeFactors.card + d.primeFactors.card = n.primeFactors.card := by
    rw [hunion2, Finset.card_union_of_disjoint hcop2.disjoint_primeFactors]
  have hca : a.primeFactors.card = 1 := by have := hpa_ne.card_pos; have := hpb_ne.card_pos; omega
  have hcb : b.primeFactors.card = 1 := by have := hpa_ne.card_pos; have := hpb_ne.card_pos; omega
  have hcc : c.primeFactors.card = 1 := by have := hpc_ne.card_pos; have := hpd_ne.card_pos; omega
  obtain ⟨pa, hpa_eq⟩ := Finset.card_eq_one.mp hca
  obtain ⟨pb, hpb_eq⟩ := Finset.card_eq_one.mp hcb
  obtain ⟨pc, hpc_eq⟩ := Finset.card_eq_one.mp hcc
  have hpc_mem : pc ∈ a.primeFactors ∪ b.primeFactors := by
    rw [← hunion1, hunion2, hpc_eq]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self pc)
  rw [hpa_eq, hpb_eq, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hpc_mem
  rcases hpc_mem with rfl | rfl
  · have ⟨hac, hbd⟩ := eq_of_primeFactors_eq_of_coprime hnab hncd hcop1 hcop2 ha0 hb0 hc0 hd0
      (hpa_eq.trans hpc_eq.symm)
    rw [hac, hbd]
  · have hnab' : n = b * a := by rw [hnab, mul_comm]
    have ⟨hbc, had⟩ := eq_of_primeFactors_eq_of_coprime hnab' hncd hcop1.symm hcop2 hb0 ha0 hc0 hd0
      (hpb_eq.trans hpc_eq.symm)
    rw [had, hbc, Finset.pair_comm]

/-- Every crystal $n$ having at most one distinct prime factor $p \equiv \pm 1 \pmod 8$ (with
arbitrarily many prime factors $q \equiv \pm 3 \pmod 8$ and arbitrary exponents) has unique
crystal components. -/
@[category textbook, AMS 11]
theorem crystals_components_unique.variants.card_mod8_le_one (n a b c d : ℕ)
    (hab : IsCrystalWithComponents n a b) (hcd : IsCrystalWithComponents n c d)
    (hmod8 : (n.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 7)).card ≤ 1) :
    ({a, b} : Finset ℕ) = {c, d} := by
  have hcop1 := coprime_of_isCrystalWithComponents hab
  have hcop2 := coprime_of_isCrystalWithComponents hcd
  have ha0 : a ≠ 0 := by have := hab.2.1; omega
  have hb0 : b ≠ 0 := by have := hab.2.2.1; omega
  have hc0 : c ≠ 0 := by have := hcd.2.1; omega
  have hd0 : d ≠ 0 := by have := hcd.2.2.1; omega
  have hlock : ∀ {x y X : ℕ}, n = x * y → 1 < x → y ≠ 0 → 2 ≤ X → x = 2 * X ^ 2 - 1 →
      x.primeFactors = n.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 7) := by
    intro x y X hnxy hx1 hy0 hX hxEq
    have hx0 : x ≠ 0 := by omega
    have hsub : x.primeFactors ⊆ n.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 7) := by
      intro p hp
      rw [Finset.mem_filter]
      refine ⟨?_, prime_mod_eight_of_dvd_two_mul_sq_sub_one (Nat.prime_of_mem_primeFactors hp)
        (by omega) (hxEq ▸ Nat.dvd_of_mem_primeFactors hp)⟩
      rw [hnxy, Nat.primeFactors_mul hx0 hy0]
      exact Finset.mem_union_left _ hp
    have hcard_ge : 1 ≤ x.primeFactors.card := (Nat.nonempty_primeFactors.mpr hx1).card_pos
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨k1, X1, Y1, -, hX1, -, -, h1⟩ := exists_pell_of_isCrystalWithComponents hab
  obtain ⟨k2, X2, Y2, -, hX2, -, -, h2⟩ := exists_pell_of_isCrystalWithComponents hcd
  have hnab' : n = b * a := by rw [hab.2.2.2.1, mul_comm]
  have hncd' : n = d * c := by rw [hcd.2.2.2.1, mul_comm]
  rcases h1 with ⟨haEq, -⟩ | ⟨hbEq, -⟩ <;> rcases h2 with ⟨hcEq, -⟩ | ⟨hdEq, -⟩
  · have hpf := (hlock hab.2.2.2.1 hab.2.1 hb0 hX1 haEq).trans
      (hlock hcd.2.2.2.1 hcd.2.1 hd0 hX2 hcEq).symm
    have ⟨hac, hbd⟩ := eq_of_primeFactors_eq_of_coprime hab.2.2.2.1 hcd.2.2.2.1 hcop1 hcop2
      ha0 hb0 hc0 hd0 hpf
    rw [hac, hbd]
  · have hpf := (hlock hab.2.2.2.1 hab.2.1 hb0 hX1 haEq).trans
      (hlock hncd' hcd.2.2.1 hc0 hX2 hdEq).symm
    have ⟨had, hbc⟩ := eq_of_primeFactors_eq_of_coprime hab.2.2.2.1 hncd' hcop1 hcop2.symm
      ha0 hb0 hd0 hc0 hpf
    rw [had, hbc, Finset.pair_comm]
  · have hpf := (hlock hnab' hab.2.2.1 ha0 hX1 hbEq).trans
      (hlock hcd.2.2.2.1 hcd.2.1 hd0 hX2 hcEq).symm
    have ⟨hbc, had⟩ := eq_of_primeFactors_eq_of_coprime hnab' hcd.2.2.2.1 hcop1.symm hcop2
      hb0 ha0 hc0 hd0 hpf
    rw [had, hbc, Finset.pair_comm]
  · have hpf := (hlock hnab' hab.2.2.1 ha0 hX1 hbEq).trans
      (hlock hncd' hcd.2.2.1 hc0 hX2 hdEq).symm
    have ⟨hbd, hac⟩ := eq_of_primeFactors_eq_of_coprime hnab' hncd' hcop1.symm hcop2.symm
      hb0 ha0 hd0 hc0 hpf
    rw [hac, hbd]

end Arxiv.«1601.03081»
