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
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Count
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Bit-parallel prime sieve and prime-gap transition counter

This file provides a self-contained, kernel-computable bit-parallel sieve over odd integers
`2 * i + 1` (`0 ≤ i < B`), a SWAR bit-parallel popcount, and a bit-parallel prime-gap transition
counter, together with soundness proofs connecting them to `Nat.nth Nat.Prime`.
-/

@[expose] public section

namespace PrimeGapBitmask

/-! ### Part 1: Bit-parallel odd prime sieve -/

/-- `repeatStep step k` has bit `j` set iff `j = q * step` for some `q < 2 ^ k`. -/
def repeatStep (step : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let r := repeatStep step k
    r ||| (r <<< (step <<< k))

/-- Fuel-bounded binary bit length of a natural number. -/
def bitLen : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n == 0 then 0 else 1 + bitLen fuel (n >>> 1)

/-- Mask of length `bits` with bit `j` set iff `step ∣ j` (when `step > 0` and `bits < 2 ^ 22`). -/
def repeatOne (step bits : ℕ) : ℕ :=
  let q := (bits + step - 1) / step
  repeatStep step (bitLen 22 q) &&& ((1 <<< bits) - 1)

/-- Marks odd multiples `d * (d + 2k) < 2 * bits + 1` in odd-index coordinates `i ↦ 2 * i + 1`. -/
def markOdd (bits d : ℕ) : ℕ :=
  let start := (d * d - 1) / 2
  if start ≥ bits then 0
  else repeatOne d (bits - start) <<< start

/-- Divide-and-conquer OR of `markOdd bits (2 * k + 3)` for `lo ≤ k < hi`, skipping indices
already marked composite in `smComp`. -/
def sieveTree (bits smComp : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ =>
    if smComp.testBit (lo + 1) then 0 else markOdd bits (2 * lo + 3)
  | dep + 1, lo, hi =>
    if lo ≥ hi then 0
    else if lo + 1 == hi then
      if smComp.testBit (lo + 1) then 0 else markOdd bits (2 * lo + 3)
    else
      let mid := (lo + hi) / 2
      sieveTree bits smComp dep lo mid ||| sieveTree bits smComp dep mid hi

/-- Composite mask on odd numbers `2 * i + 1` (`0 ≤ i < bits`), including bit `0` (`1`). -/
def compMask (bits smComp dep kMax : ℕ) : ℕ :=
  1 ||| sieveTree bits smComp dep 0 kMax

/-- Prime mask on odd numbers `2 * i + 1` (`0 ≤ i < bits`). -/
def oddPrimeMask (bits smComp dep kMax : ℕ) : ℕ :=
  ((1 <<< bits) - 1) ^^^ compMask bits smComp dep kMax

lemma one_shiftLeft_eq_two_pow (n : ℕ) : 1 <<< n = 2 ^ n := by
  simp [Nat.shiftLeft_eq]

lemma testBit_two_pow_sub_one (n i : ℕ) : ((2 ^ n - 1 : ℕ)).testBit i = decide (i < n) := by
  rw [Nat.testBit_two_pow_sub_one]

lemma testBit_one_shiftLeft_sub_one (n i : ℕ) :
    ((1 <<< n) - 1).testBit i = decide (i < n) := by
  rw [one_shiftLeft_eq_two_pow, Nat.testBit_two_pow_sub_one]

lemma bitLen_spec (fuel n : ℕ) (hn : n < 2 ^ fuel) : n < 2 ^ bitLen fuel n := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst this
    simp [bitLen]
  | succ fuel ih =>
    by_cases h0 : n = 0
    · subst h0; simp [bitLen]
    · have hbeq : (n == 0) = false := beq_false_of_ne h0
      simp only [bitLen, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_eq_div_pow, pow_one]
      have hdiv : n / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        simpa [pow_succ] using hn
      have hih := ih (n / 2) hdiv
      rw [pow_add, pow_one]
      omega

lemma testBit_repeatStep (step k j : ℕ) :
    (repeatStep step k).testBit j = true ↔ ∃ q < 2 ^ k, j = q * step := by
  induction k generalizing j with
  | zero =>
    simp only [repeatStep, pow_zero, Nat.lt_one_iff, exists_eq_left, zero_mul]
    cases j with
    | zero => simp
    | succ j => simp [Nat.testBit_succ]
  | succ k ih =>
    simp only [repeatStep, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    simp only [Nat.shiftLeft_eq]
    constructor
    · rintro (h | ⟨hle, h⟩)
      · obtain ⟨q, hq, rfl⟩ := (ih j).mp h
        exact ⟨q, lt_trans hq (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)), rfl⟩
      · obtain ⟨q, hq, hsub⟩ := (ih (j - step * 2 ^ k)).mp h
        refine ⟨q + 2 ^ k, ?_, ?_⟩
        · rw [pow_succ]; omega
        · rw [add_mul, mul_comm (2 ^ k) step]; omega
    · rintro ⟨q, hq, rfl⟩
      by_cases hqlt : q < 2 ^ k
      · left; exact (ih _).mpr ⟨q, hqlt, rfl⟩
      · right
        have hge : 2 ^ k ≤ q := Nat.le_of_not_lt hqlt
        have hmul : step * 2 ^ k ≤ q * step := by
          rw [mul_comm step (2 ^ k)]
          exact Nat.mul_le_mul_right step hge
        refine ⟨hmul, (ih _).mpr ⟨q - 2 ^ k, ?_, ?_⟩⟩
        · rw [pow_succ] at hq; omega
        · rw [Nat.sub_mul, mul_comm (2 ^ k) step]

lemma testBit_repeatOne (step bits j : ℕ) (hstep : 0 < step) (hbits : bits < 2 ^ 22) :
    (repeatOne step bits).testBit j = true ↔ j < bits ∧ step ∣ j := by
  simp only [repeatOne, Nat.testBit_land, testBit_one_shiftLeft_sub_one, Bool.and_eq_true,
    decide_eq_true_eq, testBit_repeatStep]
  constructor
  · rintro ⟨⟨q, _, rfl⟩, hj⟩
    exact ⟨hj, ⟨q, mul_comm q step⟩⟩
  · rintro ⟨hj, ⟨q, rfl⟩⟩
    refine ⟨⟨q, ?_, mul_comm step q⟩, hj⟩
    have hq_le : q < (bits + step - 1) / step := by
      have h1 : step * q + 1 ≤ bits := hj
      have h2 : step * (q + 1) ≤ bits + step - 1 := by
        rw [mul_add, mul_one]; omega
      have h3 : q + 1 ≤ (bits + step - 1) / step :=
        (Nat.le_div_iff_mul_le hstep).mpr (by rw [mul_comm]; exact h2)
      omega
    have hdiv_lt : (bits + step - 1) / step < 2 ^ 22 := by
      rw [Nat.div_lt_iff_lt_mul hstep]
      rcases Nat.eq_or_lt_of_le hstep with rfl | hgt
      · omega
      · have : 2 ^ 22 + step ≤ 2 ^ 22 * step := by nlinarith
        omega
    exact lt_trans hq_le (bitLen_spec 22 _ hdiv_lt)

lemma testBit_markOdd (bits d i : ℕ) (hd : 3 ≤ d) (hodd : Odd d) (hbits : bits < 2 ^ 22) :
    (markOdd bits d).testBit i = true ↔ i < bits ∧ d * d ≤ 2 * i + 1 ∧ d ∣ (2 * i + 1) := by
  unfold markOdd
  dsimp only
  set start := (d * d - 1) / 2
  have hodd_sq : Odd (d * d) := hodd.mul hodd
  have hstart_eq : 2 * start + 1 = d * d := by
    obtain ⟨m, hm⟩ := hodd_sq
    have : start = m := by dsimp [start]; omega
    omega
  split_ifs with hge
  · constructor
    · intro h; simp at h
    · rintro ⟨hi, hle, _⟩; omega
  · have hlt : start < bits := Nat.lt_of_not_ge hge
    have hrem_lt : bits - start < 2 ^ 22 := by omega
    simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    rw [testBit_repeatOne d (bits - start) (i - start) (by omega) hrem_lt]
    constructor
    · rintro ⟨hle, hsub, hdvd⟩
      refine ⟨by omega, by omega, ?_⟩
      obtain ⟨q, hq⟩ := hdvd
      have : 2 * i + 1 = d * d + 2 * (d * q) := by omega
      rw [this]
      exact ⟨d + 2 * q, by ring⟩
    · rintro ⟨hi, hsq, hdvd⟩
      refine ⟨by omega, by omega, ?_⟩
      have h2 : d ∣ 2 * (i - start) := by
        have hdiff : 2 * (i - start) = (2 * i + 1) - d * d := by omega
        rw [hdiff]
        exact Nat.dvd_sub hdvd (dvd_mul_left d d)
      have hcop : Nat.Coprime d 2 := by
        obtain ⟨m, rfl⟩ := hodd
        exact Nat.coprime_two_right.mpr (by simp)
      exact hcop.dvd_of_dvd_mul_left h2

lemma testBit_sieveTree_sound (bits smComp dep lo hi i : ℕ) (hbits : bits < 2 ^ 22)
    (h : (sieveTree bits smComp dep lo hi).testBit i = true) :
    i < bits ∧ ¬ Nat.Prime (2 * i + 1) := by
  induction dep generalizing lo hi with
  | zero =>
    unfold sieveTree at h
    split_ifs at h
    · simp at h
    · have hd : 3 ≤ 2 * lo + 3 := by omega
      have hodd : Odd (2 * lo + 3) := ⟨lo + 1, by ring⟩
      obtain ⟨hi_lt, hsq, hdvd⟩ := (testBit_markOdd bits (2 * lo + 3) i hd hodd hbits).mp h
      refine ⟨hi_lt, fun hp => ?_⟩
      rcases hp.eq_one_or_self_of_dvd (2 * lo + 3) hdvd with h1 | hself
      · omega
      · nlinarith
  | succ dep ih =>
    unfold sieveTree at h
    split_ifs at h with h1 h2 h3
    · simp at h
    · simp at h
    · have hd : 3 ≤ 2 * lo + 3 := by omega
      have hodd : Odd (2 * lo + 3) := ⟨lo + 1, by ring⟩
      obtain ⟨hi_lt, hsq, hdvd⟩ := (testBit_markOdd bits (2 * lo + 3) i hd hodd hbits).mp h
      refine ⟨hi_lt, fun hp => ?_⟩
      rcases hp.eq_one_or_self_of_dvd (2 * lo + 3) hdvd with h1' | hself
      · omega
      · nlinarith
    · simp only [Nat.testBit_lor, Bool.or_eq_true] at h
      rcases h with hl | hr
      · exact ih _ _ hl
      · exact ih _ _ hr

lemma testBit_sieveTree_complete (bits smComp dep lo hi k i : ℕ)
    (hlen : hi - lo ≤ 2 ^ dep) (hk_lo : lo ≤ k) (hk_hi : k < hi)
    (hsm : smComp.testBit (k + 1) = false)
    (hmark : (markOdd bits (2 * k + 3)).testBit i = true) :
    (sieveTree bits smComp dep lo hi).testBit i = true := by
  induction dep generalizing lo hi with
  | zero =>
    have hEq : lo = k := by simp at hlen; omega
    subst hEq
    simp [sieveTree, hsm, hmark]
  | succ dep ih =>
    unfold sieveTree
    have hnotge : ¬ lo ≥ hi := by omega
    rw [if_neg hnotge]
    by_cases h1 : lo + 1 = hi
    · have hbeq : (lo + 1 == hi) = true := beq_iff_eq.mpr h1
      have hEq : lo = k := by omega
      subst hEq
      simp [hbeq, hsm, hmark]
    · have hbeq : (lo + 1 == hi) = false := beq_false_of_ne h1
      rw [if_neg (by simp [hbeq])]
      simp only [Nat.testBit_lor, Bool.or_eq_true]
      set mid := (lo + hi) / 2
      have hleft_len : mid - lo ≤ 2 ^ dep := by
        rw [pow_succ] at hlen; omega
      have hright_len : hi - mid ≤ 2 ^ dep := by
        rw [pow_succ] at hlen; omega
      by_cases hkm : k < mid
      · left; exact ih lo mid hleft_len hk_lo hkm
      · right; exact ih mid hi hright_len (Nat.le_of_not_lt hkm) hk_hi

lemma testBit_compMask_sound (bits smComp dep kMax i : ℕ) (hbits_pos : 0 < bits)
    (hbits : bits < 2 ^ 22) (h : (compMask bits smComp dep kMax).testBit i = true) :
    i < bits ∧ ¬ Nat.Prime (2 * i + 1) := by
  simp only [compMask, Nat.testBit_lor, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · cases i with
    | zero => exact ⟨hbits_pos, by decide⟩
    | succ i => simp [Nat.testBit_succ] at h1
  · exact testBit_sieveTree_sound bits smComp dep 0 kMax i hbits h2

lemma testBit_oddPrimeMask_iff (bits smComp dep kMax i : ℕ)
    (hbits_pos : 0 < bits) (hbits : bits < 2 ^ 22)
    (hkMax_len : kMax ≤ 2 ^ dep)
    (hbound : 2 * bits ≤ (2 * kMax + 3) ^ 2)
    (hsm_sound : ∀ k, smComp.testBit k = true → ¬ Nat.Prime (2 * k + 1)) :
    (oddPrimeMask bits smComp dep kMax).testBit i = true ↔
      i < bits ∧ Nat.Prime (2 * i + 1) := by
  simp only [oddPrimeMask, Nat.testBit_xor, testBit_one_shiftLeft_sub_one]
  by_cases hi : i < bits
  · simp only [decide_eq_true hi, Bool.true_xor, Bool.not_eq_true']
    constructor
    · intro hcomp
      refine ⟨hi, ?_⟩
      by_contra hnp
      have htrue : (compMask bits smComp dep kMax).testBit i = true := by
        cases i with
        | zero => simp [compMask]
        | succ i' =>
          have hm_gt1 : 1 < 2 * (i' + 1) + 1 := by omega
          set p := (2 * (i' + 1) + 1).minFac
          have hp : p.Prime := Nat.minFac_prime (by omega)
          have hp_dvd : p ∣ 2 * (i' + 1) + 1 := Nat.minFac_dvd _
          have hp_sq : p * p ≤ 2 * (i' + 1) + 1 := by
            have hne : p ≠ 2 * (i' + 1) + 1 := fun heq => hnp (heq ▸ hp)
            have hle := Nat.minFac_sq_le_self (by omega) hnp
            simpa [sq] using hle
          have hp_odd : Odd p := by
            by_contra hev
            rw [Nat.not_odd_iff_even] at hev
            have h2dvd : 2 ∣ p := even_iff_two_dvd.mp hev
            have h2m : 2 ∣ 2 * (i' + 1) + 1 := dvd_trans h2dvd hp_dvd
            omega
          have hp_ge3 : 3 ≤ p := by
            have := hp.two_le
            obtain ⟨m, hm⟩ := hp_odd
            omega
          obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 3 := ⟨(p - 3) / 2, by obtain ⟨m, hm⟩ := hp_odd; omega⟩
          have hk_lt : k < kMax := by
            have : (2 * k + 3) ^ 2 < (2 * kMax + 3) ^ 2 := by
              have : p * p < 2 * bits := by omega
              rw [sq, ← hk]; exact lt_of_lt_of_le this hbound
            nlinarith
          have hsm_false : smComp.testBit (k + 1) = false := by
            cases hst : smComp.testBit (k + 1)
            · rfl
            · exfalso
              have := hsm_sound (k + 1) hst
              have hEq : 2 * (k + 1) + 1 = p := by omega
              rw [hEq] at this
              exact this hp
          have hmark : (markOdd bits (2 * k + 3)).testBit (i' + 1) = true := by
            rw [testBit_markOdd bits (2 * k + 3) (i' + 1) (by omega) ⟨k + 1, by ring⟩ hbits]
            rw [← hk]
            exact ⟨hi, hp_sq, hp_dvd⟩
          simp only [compMask, Nat.testBit_lor, Bool.or_eq_true]
          right
          exact testBit_sieveTree_complete bits smComp dep 0 kMax k (i' + 1)
            (by omega) (Nat.zero_le k) hk_lt hsm_false hmark
      rw [hcomp] at htrue
      exact Bool.false_ne_true htrue
    · rintro ⟨_, hp⟩
      cases hc : (compMask bits smComp dep kMax).testBit i
      · rfl
      · exfalso
        exact (testBit_compMask_sound bits smComp dep kMax i hbits_pos hbits hc).2 hp
  · simp only [decide_eq_false hi, Bool.false_xor]
    constructor
    · intro hc
      exfalso
      exact hi (testBit_compMask_sound bits smComp dep kMax i hbits_pos hbits hc).1
    · rintro ⟨h', _⟩
      exact (hi h').elim

lemma oddPrimeMask_lt (bits smComp dep kMax : ℕ) (hbits_pos : 0 < bits) (hbits : bits < 2 ^ 22) :
    oddPrimeMask bits smComp dep kMax < 2 ^ bits := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  cases h : (oddPrimeMask bits smComp dep kMax).testBit i
  · rfl
  · exfalso
    simp only [oddPrimeMask, Nat.testBit_xor, testBit_one_shiftLeft_sub_one,
      decide_eq_false (Nat.not_lt.mpr hi), Bool.false_xor] at h
    have := (testBit_compMask_sound bits smComp dep kMax i hbits_pos hbits h).1
    omega

/-! ### Part 2: SWAR bit-parallel popcount -/

/-- Helper doubling a bit-pattern `acc` with stride `shift`, `k` times. -/
def swarMaskGo : ℕ → ℕ → ℕ → ℕ
  | 0, acc, _ => acc
  | k + 1, acc, shift => swarMaskGo k (acc ||| (acc <<< shift)) (shift * 2)

/-- Alternating mask of `2 ^ j` ones followed by `2 ^ j` zeros, spanning `2 ^ E` bits. -/
def swarMask (E j : ℕ) : ℕ :=
  let w := 1 <<< j
  let unit := (1 <<< w) - 1
  swarMaskGo (E - 1 - j) unit (2 * w)

/-- One SWAR reduction stage combining adjacent `2 ^ j`-bit fields into `2 ^ (j + 1)`-bit sums. -/
def swarStep (E j x : ℕ) : ℕ :=
  let m := swarMask E j
  (x &&& m) + ((x >>> (1 <<< j)) &&& m)

/-- First `j` SWAR reduction stages on a `2 ^ E`-bit integer. -/
def swarLoop (E : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x => swarStep E j (swarLoop E j x)

/-- Bit-parallel popcount of a `2 ^ E`-bit natural number. -/
def swarPopcount (E x : ℕ) : ℕ := swarLoop E E x

/-- Extract the `b`-th `w`-bit slot of `x`. -/
def slot (w x b : ℕ) : ℕ := (x / 2 ^ (b * w)) % 2 ^ w

lemma testBit_swarMaskGo_gen (w : ℕ) (hw : 0 < w) :
    ∀ (k m : ℕ) (acc : ℕ), 2 * w ∣ m →
      (∀ t, acc.testBit t = true ↔ t < m ∧ (t / w) % 2 = 0) →
      ∀ i, (swarMaskGo k acc m).testBit i = true ↔ i < 2 ^ k * m ∧ (i / w) % 2 = 0 := by
  intro k
  induction k with
  | zero =>
    intro m acc _ hacc i
    simpa [swarMaskGo] using hacc i
  | succ k ih =>
    intro m acc hm hacc i
    simp only [swarMaskGo]
    have h2m : 2 * w ∣ m * 2 := dvd_mul_of_dvd_left hm 2
    have hstep : ∀ t, (acc ||| (acc <<< m)).testBit t = true ↔ t < m * 2 ∧ (t / w) % 2 = 0 := by
      intro t
      simp only [Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, hacc]
      obtain ⟨c, rfl⟩ := hm
      constructor
      · rintro (⟨ht, hmod⟩ | ⟨hle, hsub, hmod⟩)
        · exact ⟨by omega, hmod⟩
        · refine ⟨by omega, ?_⟩
          have hdiv : (t - 2 * w * c) / w + 2 * c = t / w := by
            have hEq : t = (t - 2 * w * c) + (2 * c) * w := by
              have : 2 * w * c = (2 * c) * w := by ring
              omega
            conv_rhs => rw [hEq]
            rw [Nat.add_mul_div_right _ _ hw]
          omega
      · rintro ⟨ht, hmod⟩
        by_cases hlt : t < 2 * w * c
        · left; exact ⟨hlt, hmod⟩
        · right
          have hle : 2 * w * c ≤ t := Nat.le_of_not_lt hlt
          refine ⟨hle, by omega, ?_⟩
          have hdiv : (t - 2 * w * c) / w + 2 * c = t / w := by
            have hEq : t = (t - 2 * w * c) + (2 * c) * w := by
              have : 2 * w * c = (2 * c) * w := by ring
              omega
            conv_rhs => rw [hEq]
            rw [Nat.add_mul_div_right _ _ hw]
          omega
    have hres := ih (m * 2) (acc ||| (acc <<< m)) h2m hstep i
    rw [hres]
    have : 2 ^ k * (m * 2) = 2 ^ (k + 1) * m := by ring
    rw [this]

lemma testBit_swarMask (E j i : ℕ) (hj : j < E) :
    (swarMask E j).testBit i = true ↔ i < 2 ^ E ∧ (i / 2 ^ j) % 2 = 0 := by
  unfold swarMask
  simp only [one_shiftLeft_eq_two_pow]
  have hw : 0 < 2 ^ j := Nat.two_pow_pos j
  have hunit : ∀ t, ((2 ^ (2 ^ j) - 1 : ℕ)).testBit t = true ↔
      t < 2 * 2 ^ j ∧ (t / 2 ^ j) % 2 = 0 := by
    intro t
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    constructor
    · intro ht
      refine ⟨by omega, ?_⟩
      rw [Nat.div_eq_of_lt ht]
    · rintro ⟨ht, hmod⟩
      have hlt2 : t / 2 ^ j < 2 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
      have h0 : t / 2 ^ j = 0 := by
        generalize hq : t / 2 ^ j = q at hlt2 hmod
        omega
      exact (Nat.div_eq_zero_iff_lt hw).mp h0
  have hres := testBit_swarMaskGo_gen (2 ^ j) hw (E - 1 - j) (2 * 2 ^ j)
    (2 ^ (2 ^ j) - 1) (dvd_refl _) hunit i
  rw [hres]
  have hexp : 2 ^ (E - 1 - j) * (2 * 2 ^ j) = 2 ^ E := by
    calc 2 ^ (E - 1 - j) * (2 * 2 ^ j)
        = 2 ^ (E - 1 - j) * 2 ^ (j + 1) := by rw [pow_succ, mul_comm (2 ^ j) 2]
      _ = 2 ^ (E - 1 - j + (j + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ E := by congr 1; omega
  rw [hexp]

lemma base_expansion (W : ℕ) :
    ∀ (m x : ℕ), x < (2 ^ W) ^ m → x = ∑ b ∈ Finset.range m, slot W x b * (2 ^ W) ^ b := by
  intro m
  induction m with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.lt_one_iff] at hx
    simp [hx]
  | succ m ih =>
    intro x hx
    rw [Finset.sum_range_succ']
    have hdiv_lt : x / 2 ^ W < (2 ^ W) ^ m := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W)]
      simpa [pow_succ, mul_comm] using hx
    have hih := ih (x / 2 ^ W) hdiv_lt
    have hslot0 : slot W x 0 * (2 ^ W) ^ 0 = x % 2 ^ W := by
      simp [slot]
    rw [hslot0]
    have hsum : ∑ b ∈ Finset.range m, slot W x (b + 1) * (2 ^ W) ^ (b + 1) =
        (∑ b ∈ Finset.range m, slot W (x / 2 ^ W) b * (2 ^ W) ^ b) * 2 ^ W := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hslot_succ : slot W x (b + 1) = slot W (x / 2 ^ W) b := by
        simp only [slot, Nat.div_div_eq_div_mul, ← pow_add]
        congr 2; ring
      rw [hslot_succ, pow_succ, mul_assoc]
    rw [hsum, ← hih, mul_comm (x / 2 ^ W) (2 ^ W)]
    have := Nat.div_add_mod x (2 ^ W)
    omega

lemma slot_sum_of_lt (W : ℕ) :
    ∀ (m : ℕ) (f : ℕ → ℕ), (∀ b < m, f b < 2 ^ W) →
      (∑ b ∈ Finset.range m, f b * (2 ^ W) ^ b) < (2 ^ W) ^ m ∧
      ∀ b < m, slot W (∑ k ∈ Finset.range m, f k * (2 ^ W) ^ k) b = f b := by
  intro m
  induction m with
  | zero =>
    intro f _
    simp
  | succ m ih =>
    intro f hf
    have hf' : ∀ b < m, f (b + 1) < 2 ^ W := fun b hb => hf (b + 1) (Nat.succ_lt_succ hb)
    obtain ⟨hlt, hslot⟩ := ih (fun b => f (b + 1)) hf'
    have hrewrite : ∑ k ∈ Finset.range (m + 1), f k * (2 ^ W) ^ k =
        f 0 + 2 ^ W * ∑ b ∈ Finset.range m, f (b + 1) * (2 ^ W) ^ b := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pow_succ]; ring
    rw [hrewrite]
    have hf0 : f 0 < 2 ^ W := hf 0 (Nat.zero_lt_succ m)
    have hB : 0 < 2 ^ W := Nat.two_pow_pos W
    constructor
    · rw [pow_succ']
      calc f 0 + 2 ^ W * ∑ b ∈ Finset.range m, f (b + 1) * (2 ^ W) ^ b
          < 2 ^ W + 2 ^ W * ((2 ^ W) ^ m - 1) := by
            have : ∑ b ∈ Finset.range m, f (b + 1) * (2 ^ W) ^ b ≤ (2 ^ W) ^ m - 1 := by omega
            have := Nat.mul_le_mul_left (2 ^ W) this
            omega
        _ = 2 ^ W * (2 ^ W) ^ m := by
            have hpos : 1 ≤ (2 ^ W) ^ m := Nat.one_le_pow _ _ hB
            have hle : 2 ^ W ≤ 2 ^ W * (2 ^ W) ^ m := by
              simpa only [mul_one] using Nat.mul_le_mul_left (2 ^ W) hpos
            rw [Nat.mul_sub_left_distrib, mul_one]
            omega
    · intro b hb
      cases b with
      | zero =>
        simp only [slot, zero_mul, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt hf0
      | succ b =>
        have hdiv : (f 0 + 2 ^ W * ∑ k ∈ Finset.range m, f (k + 1) * (2 ^ W) ^ k) / 2 ^ W =
            ∑ k ∈ Finset.range m, f (k + 1) * (2 ^ W) ^ k := by
          rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hf0, zero_add]
        have hslot_eq : slot W (f 0 + 2 ^ W * ∑ k ∈ Finset.range m, f (k + 1) * (2 ^ W) ^ k)
            (b + 1) = slot W (∑ k ∈ Finset.range m, f (k + 1) * (2 ^ W) ^ k) b := by
          simp only [slot]
          rw [show (b + 1) * W = W + b * W by ring, pow_add, ← Nat.div_div_eq_div_mul, hdiv]
        rw [hslot_eq]
        exact hslot b (Nat.lt_of_succ_lt_succ hb)

lemma testBit_slot (w x b t : ℕ) :
    (slot w x b).testBit t = (decide (t < w) && x.testBit (b * w + t)) := by
  simp only [slot, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm t (b * w)]

lemma slot_masked_even (E j x b : ℕ) (hj : j < E) (hb : b < 2 ^ (E - (j + 1))) :
    slot (2 ^ (j + 1)) (x &&& swarMask E j) b = slot (2 ^ j) x (2 * b) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_slot, testBit_slot]
  simp only [Nat.testBit_land]
  by_cases ht1 : t < 2 ^ j
  · have ht2 : t < 2 ^ (j + 1) := lt_trans ht1 (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j))
    have hidx : b * 2 ^ (j + 1) + t = 2 * b * 2 ^ j + t := by rw [pow_succ]; ring
    have hltE : b * 2 ^ (j + 1) + t < 2 ^ E := by
      have h1 : (b + 1) * 2 ^ (j + 1) ≤ 2 ^ E := by
        calc (b + 1) * 2 ^ (j + 1) ≤ 2 ^ (E - (j + 1)) * 2 ^ (j + 1) :=
              Nat.mul_le_mul_right _ hb
          _ = 2 ^ (E - (j + 1) + (j + 1)) := (pow_add 2 _ _).symm
          _ = 2 ^ E := by congr 1; omega
      rw [add_mul, one_mul] at h1; omega
    have hmod : (b * 2 ^ (j + 1) + t) / 2 ^ j % 2 = 0 := by
      rw [hidx, mul_comm (2 * b) (2 ^ j), Nat.mul_add_div (Nat.two_pow_pos j),
        Nat.div_eq_of_lt ht1, add_zero]
      simp
    have hmask : (swarMask E j).testBit (b * 2 ^ (j + 1) + t) = true :=
      (testBit_swarMask E j _ hj).mpr ⟨hltE, hmod⟩
    rw [hmask]
    simp only [decide_eq_true ht1, decide_eq_true ht2, Bool.true_and, Bool.and_true, hidx]
  · simp only [decide_eq_false ht1, Bool.false_and]
    by_cases ht2 : t < 2 ^ (j + 1)
    · simp only [decide_eq_true ht2, Bool.true_and]
      have hdiv : (b * 2 ^ (j + 1) + t) / 2 ^ j = 2 * b + 1 := by
        have hidx : b * 2 ^ (j + 1) + t = 2 ^ j * (2 * b) + t := by rw [pow_succ]; ring
        rw [hidx, Nat.mul_add_div (Nat.two_pow_pos j)]
        have hqt : t / 2 ^ j = 1 := by
          have h1 : 1 ≤ t / 2 ^ j := (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr (by omega)
          have h2 : t / 2 ^ j < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)).mpr
            (by rw [pow_succ] at ht2; omega)
          omega
        omega
      have hmask : (swarMask E j).testBit (b * 2 ^ (j + 1) + t) = false := by
        cases h : (swarMask E j).testBit (b * 2 ^ (j + 1) + t)
        · rfl
        · exfalso
          have := ((testBit_swarMask E j _ hj).mp h).2
          rw [hdiv] at this
          omega
      simp [hmask]
    · simp [ht2]

lemma slot_masked_odd (E j x b : ℕ) (hj : j < E) (hb : b < 2 ^ (E - (j + 1))) :
    slot (2 ^ (j + 1)) ((x >>> (1 <<< j)) &&& swarMask E j) b = slot (2 ^ j) x (2 * b + 1) := by
  rw [slot_masked_even E j (x >>> (1 <<< j)) b hj hb]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_slot, testBit_slot, Nat.testBit_shiftRight, one_shiftLeft_eq_two_pow]
  congr 2
  ring

lemma land_swarMask_lt (E j x : ℕ) (hj : j < E) :
    x &&& swarMask E j < 2 ^ (2 ^ E) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  cases h : (x &&& swarMask E j).testBit i
  · rfl
  · exfalso
    simp only [Nat.testBit_land, Bool.and_eq_true] at h
    have := ((testBit_swarMask E j i hj).mp h.2).1
    omega

lemma swarLoop_spec (E x : ℕ) (hx : x < 2 ^ (2 ^ E)) :
    ∀ j ≤ E, swarLoop E j x < 2 ^ (2 ^ E) ∧
      ∀ b < 2 ^ (E - j),
        slot (2 ^ j) (swarLoop E j x) b =
          ((Finset.range (2 ^ j)).filter (fun t => x.testBit (b * 2 ^ j + t))).card := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨hx, fun b _ => ?_⟩
    simp only [swarLoop, pow_zero, Finset.range_one, mul_one, slot, pow_one]
    have hbit : (x / 2 ^ b) % 2 = if x.testBit b then 1 else 0 := by
      have hlt : (x / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by decide)
      cases h : (x / 2 ^ b) % 2 with
      | zero =>
        have htb : x.testBit b = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq, h]; rfl
        simp [htb]
      | succ k =>
        have hk : k = 0 := by omega
        subst hk
        have htb : x.testBit b = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, h]; rfl
        simp [htb]
    rw [hbit]
    cases hxbit : x.testBit b <;> simp [Finset.filter_singleton, hxbit]
  | succ j ih =>
    intro hjE
    obtain ⟨hprev_lt, hprev_slot⟩ := ih (Nat.le_of_succ_le hjE)
    set y := swarLoop E j x
    have hjlt : j < E := hjE
    set W := 2 ^ (j + 1)
    set m := 2 ^ (E - (j + 1))
    have hWm : (2 ^ W) ^ m = 2 ^ (2 ^ E) := by
      rw [← pow_mul]
      congr 1
      dsimp [W, m]
      rw [mul_comm, ← pow_add]
      congr 1; omega
    set A := y &&& swarMask E j
    set C := (y >>> (1 <<< j)) &&& swarMask E j
    have hA_lt : A < (2 ^ W) ^ m := hWm ▸ land_swarMask_lt E j y hjlt
    have hC_lt : C < (2 ^ W) ^ m := hWm ▸ land_swarMask_lt E j _ hjlt
    have hA_exp := base_expansion W m A hA_lt
    have hC_exp := base_expansion W m C hC_lt
    have hsum_eq : swarLoop E (j + 1) x =
        ∑ b ∈ Finset.range m, (slot W A b + slot W C b) * (2 ^ W) ^ b := by
      change A + C = _
      conv_lhs => rw [hA_exp, hC_exp]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => (add_mul _ _ _).symm
    have hbound : ∀ b < m, slot W A b + slot W C b < 2 ^ W := by
      intro b hb
      rw [slot_masked_even E j y b hjlt hb, slot_masked_odd E j y b hjlt hb]
      have h2b : 2 * b < 2 ^ (E - j) := by
        have : 2 * 2 ^ (E - (j + 1)) = 2 ^ (E - j) := by
          rw [mul_comm, ← pow_succ]; congr 1; omega
        omega
      have h2b1 : 2 * b + 1 < 2 ^ (E - j) := by
        have : 2 * 2 ^ (E - (j + 1)) = 2 ^ (E - j) := by
          rw [mul_comm, ← pow_succ]; congr 1; omega
        omega
      rw [hprev_slot (2 * b) h2b, hprev_slot (2 * b + 1) h2b1]
      have hc1 : ((Finset.range (2 ^ j)).filter (fun t => x.testBit (2 * b * 2 ^ j + t))).card ≤ 2 ^ j :=
        (Finset.card_filter_le _ _).trans (by simp)
      have hc2 : ((Finset.range (2 ^ j)).filter (fun t => x.testBit ((2 * b + 1) * 2 ^ j + t))).card ≤ 2 ^ j :=
        (Finset.card_filter_le _ _).trans (by simp)
      have hW_gt : 2 * 2 ^ j < 2 ^ W := by
        have : W = 2 * 2 ^ j := by dsimp [W]; rw [pow_succ, mul_comm]
        rw [← this]
        exact Nat.lt_two_pow_self
      omega
    obtain ⟨hnew_lt, hnew_slot⟩ := slot_sum_of_lt W m (fun b => slot W A b + slot W C b) hbound
    rw [← hsum_eq] at hnew_lt hnew_slot
    refine ⟨hWm ▸ hnew_lt, fun b hb => ?_⟩
    rw [hnew_slot b hb, slot_masked_even E j y b hjlt hb, slot_masked_odd E j y b hjlt hb]
    have h2b : 2 * b < 2 ^ (E - j) := by
      have : 2 * 2 ^ (E - (j + 1)) = 2 ^ (E - j) := by
        rw [mul_comm, ← pow_succ]; congr 1; omega
      omega
    have h2b1 : 2 * b + 1 < 2 ^ (E - j) := by
      have : 2 * 2 ^ (E - (j + 1)) = 2 ^ (E - j) := by
        rw [mul_comm, ← pow_succ]; congr 1; omega
      omega
    rw [hprev_slot (2 * b) h2b, hprev_slot (2 * b + 1) h2b1]
    have hrange : Finset.range (2 ^ (j + 1)) =
        Finset.range (2 ^ j) ∪ (Finset.range (2 ^ j)).map (addLeftEmbedding (2 ^ j)) := by
      ext t
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_map, addLeftEmbedding_apply]
      constructor
      · intro ht
        by_cases h : t < 2 ^ j
        · left; exact h
        · right; refine ⟨t - 2 ^ j, ?_, by omega⟩
          rw [pow_succ] at ht; omega
      · rintro (h | ⟨u, hu, rfl⟩)
        · rw [pow_succ]; omega
        · rw [pow_succ]; omega
    have hdisj : Disjoint (Finset.range (2 ^ j))
        ((Finset.range (2 ^ j)).map (addLeftEmbedding (2 ^ j))) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply] at ht1 ht2
      obtain ⟨u, _, rfl⟩ := ht2
      omega
    rw [hrange, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj)]
    congr 1
    · refine congrArg Finset.card (Finset.filter_congr fun t _ => ?_)
      have : 2 * b * 2 ^ j + t = b * 2 ^ (j + 1) + t := by rw [pow_succ]; ring
      rw [this]
    · rw [Finset.filter_map, Finset.card_map]
      refine congrArg Finset.card (Finset.filter_congr fun t _ => ?_)
      simp only [Function.comp_apply, addLeftEmbedding_apply]
      have : (2 * b + 1) * 2 ^ j + t = b * 2 ^ (j + 1) + (2 ^ j + t) := by rw [pow_succ]; ring
      rw [this]

lemma swarPopcount_eq_card (E x : ℕ) (hx : x < 2 ^ (2 ^ E)) :
    swarPopcount E x = ((Finset.range (2 ^ E)).filter (fun i => x.testBit i)).card := by
  obtain ⟨hlt, hslot⟩ := swarLoop_spec E x hx E (le_refl E)
  have h0 := hslot 0 (by simp)
  have hslot0 : slot (2 ^ E) (swarLoop E E x) 0 = swarPopcount E x := by
    simp only [slot, zero_mul, pow_zero, Nat.div_one, swarPopcount]
    exact Nat.mod_eq_of_lt hlt
  rw [← hslot0, h0]
  simp

/-! ### Part 3: Bit-parallel consecutive-gap comparison -/

/-- `NextBit P i d` holds when `i` and `i + d` (`d ≥ 1`) are consecutive set bits of `P`. -/
def NextBit (P i d : ℕ) : Prop :=
  0 < d ∧ P.testBit i = true ∧ P.testBit (i + d) = true ∧
    ∀ t, 0 < t → t < d → P.testBit (i + t) = false

lemma NextBit.unique {P i d₁ d₂ : ℕ} (h₁ : NextBit P i d₁) (h₂ : NextBit P i d₂) :
    d₁ = d₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := h₂.2.2.2 d₁ h₁.1 hlt
    rw [h₁.2.2.1] at this; exact Bool.noConfusion this
  · have := h₁.2.2.2 d₂ h₂.1 hgt
    rw [h₂.2.2.1] at this; exact Bool.noConfusion this

lemma NextBit.unique_left {P i₁ d₁ i₂ d₂ : ℕ} (h₁ : NextBit P i₁ d₁) (h₂ : NextBit P i₂ d₂)
    (heq : i₁ + d₁ = i₂ + d₂) : i₁ = i₂ ∧ d₁ = d₂ := by
  have hd1 := h₁.1
  have hd2 := h₂.1
  by_cases h : i₁ = i₂
  · subst h; exact ⟨rfl, by omega⟩
  · exfalso
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have := h₁.2.2.2 (i₂ - i₁) (by omega) (by omega)
      have hidx : i₁ + (i₂ - i₁) = i₂ := by omega
      rw [hidx, h₂.2.1] at this; exact Bool.noConfusion this
    · have := h₂.2.2.2 (i₁ - i₂) (by omega) (by omega)
      have hidx : i₂ + (i₁ - i₂) = i₁ := by omega
      rw [hidx, h₁.2.1] at this; exact Bool.noConfusion this

/-- Bit-parallel gap-transition scanner over gap distances `d, d + 1, ..., d + k - 1`. -/
def gapGo (P : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _, openM, _, _, incM, decM => (openM, incM, decM)
  | k + 1, d, openM, prevLt, nextLt, incM, decM =>
    let nxt := openM &&& (P >>> d)
    let prv := nxt <<< d
    gapGo P k (d + 1) (openM ^^^ nxt) (prevLt ||| prv) (nextLt ||| nxt)
      (incM ||| (nxt &&& prevLt)) (decM ||| (prv &&& nextLt))

/-- Loop invariant for `gapGo` after processing all distances `1 ≤ t < d`. -/
structure GapInv (P d openM prevLt nextLt incM decM : ℕ) : Prop where
  open_iff : ∀ i, openM.testBit i = true ↔
    P.testBit i = true ∧ ∀ t, 0 < t → t < d → P.testBit (i + t) = false
  prev_iff : ∀ j, prevLt.testBit j = true ↔
    ∃ d1, 0 < d1 ∧ d1 < d ∧ d1 ≤ j ∧ NextBit P (j - d1) d1
  next_iff : ∀ j, nextLt.testBit j = true ↔
    ∃ d2, 0 < d2 ∧ d2 < d ∧ NextBit P j d2
  inc_iff : ∀ j, incM.testBit j = true ↔
    ∃ d1 d2, 0 < d1 ∧ d1 < d2 ∧ d2 < d ∧ d1 ≤ j ∧ NextBit P (j - d1) d1 ∧ NextBit P j d2
  dec_iff : ∀ j, decM.testBit j = true ↔
    ∃ d1 d2, 0 < d2 ∧ d2 < d1 ∧ d1 < d ∧ d1 ≤ j ∧ NextBit P (j - d1) d1 ∧ NextBit P j d2

lemma gapInv_init (P : ℕ) : GapInv P 1 P 0 0 0 0 where
  open_iff i := ⟨fun h => ⟨h, fun _ ht1 ht2 => by omega⟩, fun h => h.1⟩
  prev_iff j := ⟨fun h => by simp at h, fun ⟨_, h1, h2, _⟩ => by omega⟩
  next_iff j := ⟨fun h => by simp at h, fun ⟨_, h1, h2, _⟩ => by omega⟩
  inc_iff j := ⟨fun h => by simp at h, fun ⟨_, _, h1, h2, h3, _⟩ => by omega⟩
  dec_iff j := ⟨fun h => by simp at h, fun ⟨_, _, h1, h2, h3, _⟩ => by omega⟩

lemma gapGo_spec (P : ℕ) :
    ∀ (k d openM prevLt nextLt incM decM : ℕ), 1 ≤ d →
      GapInv P d openM prevLt nextLt incM decM →
      let r := gapGo P k d openM prevLt nextLt incM decM
      (∀ i, r.1.testBit i = true ↔
        P.testBit i = true ∧ ∀ t, 0 < t → t < d + k → P.testBit (i + t) = false) ∧
      (∀ j, r.2.1.testBit j = true ↔
        ∃ d1 d2, 0 < d1 ∧ d1 < d2 ∧ d2 < d + k ∧ d1 ≤ j ∧ NextBit P (j - d1) d1 ∧ NextBit P j d2) ∧
      (∀ j, r.2.2.testBit j = true ↔
        ∃ d1 d2, 0 < d2 ∧ d2 < d1 ∧ d1 < d + k ∧ d1 ≤ j ∧ NextBit P (j - d1) d1 ∧ NextBit P j d2) := by
  intro k
  induction k with
  | zero =>
    intro d openM prevLt nextLt incM decM _ hinv
    simpa only [gapGo, add_zero] using ⟨hinv.open_iff, hinv.inc_iff, hinv.dec_iff⟩
  | succ k ih =>
    intro d openM prevLt nextLt incM decM hd hinv
    set nxt := openM &&& (P >>> d)
    set prv := nxt <<< d
    have hnxt : ∀ i, nxt.testBit i = true ↔ NextBit P i d := by
      intro i
      simp only [nxt, Nat.testBit_land, Nat.testBit_shiftRight, Bool.and_eq_true,
        hinv.open_iff, NextBit]
      constructor
      · rintro ⟨⟨hPi, hall⟩, hPid⟩
        exact ⟨hd, hPi, by rwa [add_comm], hall⟩
      · rintro ⟨_, hPi, hPid, hall⟩
        exact ⟨⟨hPi, hall⟩, by rwa [add_comm]⟩
    have hprv : ∀ j, prv.testBit j = true ↔ d ≤ j ∧ NextBit P (j - d) d := by
      intro j
      simp only [prv, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, hnxt]
    have hinv' : GapInv P (d + 1) (openM ^^^ nxt) (prevLt ||| prv) (nextLt ||| nxt)
        (incM ||| (nxt &&& prevLt)) (decM ||| (prv &&& nextLt)) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i
        simp only [Nat.testBit_xor]
        cases ho : openM.testBit i
        · have hn : nxt.testBit i = false := by simp [nxt, ho]
          simp only [hn, Bool.xor_false, Bool.false_eq_true, false_iff]
          rintro ⟨hPi, hall⟩
          have := (hinv.open_iff i).mpr ⟨hPi, fun t ht1 ht2 => hall t ht1 (by omega)⟩
          rw [ho] at this; exact Bool.false_ne_true this
        · have ⟨hPi, hall⟩ := (hinv.open_iff i).mp ho
          simp only [Bool.true_xor, Bool.not_eq_true']
          constructor
          · intro hn
            refine ⟨hPi, fun t ht1 ht2 => ?_⟩
            by_cases htd : t < d
            · exact hall t ht1 htd
            · have heq : t = d := by omega
              subst t
              cases hp : P.testBit (i + d)
              · rfl
              · exfalso
                have : nxt.testBit i = true := (hnxt i).mpr ⟨hd, hPi, hp, hall⟩
                rw [hn] at this; exact Bool.noConfusion this
          · rintro ⟨_, hall'⟩
            cases hn : nxt.testBit i
            · rfl
            · exfalso
              have hPid := ((hnxt i).mp hn).2.2.1
              have hfalse := hall' d hd (Nat.lt_succ_self d)
              rw [hPid] at hfalse; exact Bool.noConfusion hfalse
      · intro j
        simp only [Nat.testBit_lor, Bool.or_eq_true, hinv.prev_iff, hprv]
        constructor
        · rintro (⟨d1, h1, h2, hle, hnb⟩ | ⟨hle, hnb⟩)
          · exact ⟨d1, h1, by omega, hle, hnb⟩
          · exact ⟨d, hd, Nat.lt_succ_self d, hle, hnb⟩
        · rintro ⟨d1, h1, h2, hle, hnb⟩
          by_cases hlt : d1 < d
          · left; exact ⟨d1, h1, hlt, hle, hnb⟩
          · right; have heq : d1 = d := by omega
            subst heq; exact ⟨hle, hnb⟩
      · intro j
        simp only [Nat.testBit_lor, Bool.or_eq_true, hinv.next_iff, hnxt]
        constructor
        · rintro (⟨d2, h1, h2, hnb⟩ | hnb)
          · exact ⟨d2, h1, by omega, hnb⟩
          · exact ⟨d, hd, Nat.lt_succ_self d, hnb⟩
        · rintro ⟨d2, h1, h2, hnb⟩
          by_cases hlt : d2 < d
          · left; exact ⟨d2, h1, hlt, hnb⟩
          · right; have heq : d2 = d := by omega
            subst heq; exact hnb
      · intro j
        simp only [Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true,
          hinv.inc_iff, hnxt, hinv.prev_iff]
        constructor
        · rintro (⟨d1, d2, h1, h2, h3, hle, hn1, hn2⟩ | ⟨hn2, ⟨d1, h1, h2, hle, hn1⟩⟩)
          · exact ⟨d1, d2, h1, h2, by omega, hle, hn1, hn2⟩
          · exact ⟨d1, d, h1, h2, Nat.lt_succ_self d, hle, hn1, hn2⟩
        · rintro ⟨d1, d2, h1, h2, h3, hle, hn1, hn2⟩
          by_cases hlt : d2 < d
          · left; exact ⟨d1, d2, h1, h2, hlt, hle, hn1, hn2⟩
          · right; have heq : d2 = d := by omega
            subst heq; exact ⟨hn2, d1, h1, h2, hle, hn1⟩
      · intro j
        simp only [Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true,
          hinv.dec_iff, hprv, hinv.next_iff]
        constructor
        · rintro (⟨d1, d2, h1, h2, h3, hle, hn1, hn2⟩ | ⟨⟨hle, hn1⟩, ⟨d2, h1, h2, hn2⟩⟩)
          · exact ⟨d1, d2, h1, h2, by omega, hle, hn1, hn2⟩
          · exact ⟨d, d2, h1, h2, Nat.lt_succ_self d, hle, hn1, hn2⟩
        · rintro ⟨d1, d2, h1, h2, h3, hle, hn1, hn2⟩
          by_cases hlt : d1 < d
          · left; exact ⟨d1, d2, h1, h2, hlt, hle, hn1, hn2⟩
          · right; have heq : d1 = d := by omega
            subst heq; exact ⟨⟨hle, hn1⟩, d2, h1, h2, hn2⟩
    have hres := ih (d + 1) _ _ _ _ _ (by omega) hinv'
    have heq : d + 1 + k = d + (k + 1) := by omega
    simpa [gapGo, heq] using hres

/-! ### Part 4: Bridge to `Nat.nth Nat.Prime` and prime-gap tug-of-war sum -/

lemma count_prime_eq_one_add_odd_card (B : ℕ) (hB : 2 ≤ B) :
    Nat.count Nat.Prime (2 * B) =
      1 + ((Finset.range B).filter (fun i => Nat.Prime (2 * i + 1))).card := by
  rw [Nat.count_eq_card_filter_range]
  set odds := (Finset.range B).filter (fun i => Nat.Prime (2 * i + 1))
  have hset : (Finset.range (2 * B)).filter Nat.Prime =
      insert 2 (odds.image (fun i => 2 * i + 1)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image, odds]
    constructor
    · rintro ⟨hp_lt, hp⟩
      rcases hp.eq_two_or_odd with rfl | hodd
      · left; rfl
      · right
        refine ⟨(p - 1) / 2, ⟨by omega, ?_⟩, by omega⟩
        have : 2 * ((p - 1) / 2) + 1 = p := by omega
        rwa [this]
    · rintro (rfl | ⟨i, ⟨hi, hp⟩, rfl⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨by omega, hp⟩
  rw [hset]
  have h2not : 2 ∉ odds.image (fun i => 2 * i + 1) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro i _ h; omega
  rw [Finset.card_insert_of_notMem h2not, Finset.card_image_of_injective _ (fun a b h => by omega)]
  omega

/-- Bit-parallel check verifying that `oddPrimeMask B smComp dep kMax` has `n` odd primes,
every odd prime below `B - 1` has its next odd prime within distance `D`, and the count of
prime-gap decreases does not exceed the count of prime-gap increases. -/
def tugOfWarCheck (E B smComp dep kMax D n : ℕ) : Bool :=
  let P := oddPrimeMask B smComp dep kMax
  let r := gapGo P D 1 P 0 0 0 0
  (r.1 == (1 <<< (B - 1))) && (swarPopcount E P == n) &&
    Nat.ble (swarPopcount E r.2.2) (swarPopcount E r.2.1)

/-- Main general bridge theorem: if `tugOfWarCheck` succeeds and `smComp` only marks odd
non-primes, then the prime-gap tug-of-war score at stage `n` is strictly positive. -/
theorem primeGapTugOfWar_pos_of_bitmask (E B smComp dep kMax D n : ℕ)
    (hB_ge2 : 2 ≤ B) (hB_lt22 : B < 2 ^ 22) (hBE : B ≤ 2 ^ E) (hn_ge2 : 2 ≤ n)
    (hkMax_len : kMax ≤ 2 ^ dep)
    (hbound : 2 * B ≤ (2 * kMax + 3) ^ 2)
    (hsm_sound : ∀ k, smComp.testBit k = true → ¬ Nat.Prime (2 * k + 1))
    (hcheck : tugOfWarCheck E B smComp dep kMax D n = true) :
    0 < ∑ k ∈ Finset.Icc 2 n,
      (((Nat.nth Nat.Prime k - Nat.nth Nat.Prime (k - 1) : ℕ) : ℤ) -
        ((Nat.nth Nat.Prime (k - 1) - Nat.nth Nat.Prime (k - 2) : ℕ) : ℤ)).sign := by
  classical
  unfold tugOfWarCheck at hcheck
  dsimp only at hcheck
  set P := oddPrimeMask B smComp dep kMax
  set r := gapGo P D 1 P 0 0 0 0
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hcheck
  rcases hcheck with ⟨⟨hopen, hcnt⟩, hle_cnt⟩
  have hP_iff : ∀ i, P.testBit i = true ↔ i < B ∧ Nat.Prime (2 * i + 1) :=
    fun i => testBit_oddPrimeMask_iff B smComp dep kMax i (by omega) hB_lt22 hkMax_len hbound hsm_sound
  have hP_ltB : P < 2 ^ B := oddPrimeMask_lt B smComp dep kMax (by omega) hB_lt22
  have hP_ltE : P < 2 ^ (2 ^ E) := lt_of_lt_of_le hP_ltB (Nat.pow_le_pow_right (by decide) hBE)
  have hgap := gapGo_spec P D 1 P 0 0 0 0 (le_refl 1) (gapInv_init P)
  obtain ⟨hopen_iff, hinc_iff, hdec_iff⟩ := hgap
  -- Prime count up to 2 * B is n + 1
  have hS_eq : (Finset.range (2 ^ E)).filter (fun i => P.testBit i) =
      (Finset.range B).filter (fun i => Nat.Prime (2 * i + 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, hP_iff]
    constructor
    · rintro ⟨_, hi, hp⟩; exact ⟨hi, hp⟩
    · rintro ⟨hi, hp⟩; exact ⟨lt_of_lt_of_le hi hBE, hi, hp⟩
  have hcard_S : ((Finset.range B).filter (fun i => Nat.Prime (2 * i + 1))).card = n := by
    rw [← hS_eq, ← swarPopcount_eq_card E P hP_ltE, hcnt]
  have hcount : Nat.count Nat.Prime (2 * B) = n + 1 := by
    rw [count_prime_eq_one_add_odd_card B hB_ge2, hcard_S, add_comm]
  -- Every k ≤ n has nth Prime k < 2 * B
  have hnth_lt : ∀ k ≤ n, Nat.nth Nat.Prime k < 2 * B := by
    intro k hk
    exact Nat.nth_lt_of_lt_count (by omega)
  -- Last odd prime is 2 * (B - 1) + 1 = 2 * B - 1
  have hlast_open : r.1.testBit (B - 1) = true := by
    rw [hopen, one_shiftLeft_eq_two_pow, Nat.testBit_two_pow_self]
  have hlast_prime : Nat.Prime (2 * (B - 1) + 1) := ((hP_iff (B - 1)).mp ((hopen_iff (B - 1)).mp hlast_open).1).2
  -- So nth Prime n = 2 * (B - 1) + 1
  have hnth_n : Nat.nth Nat.Prime n = 2 * (B - 1) + 1 := by
    have hcount_last : Nat.count Nat.Prime (2 * (B - 1) + 1) = n := by
      have hsucc : 2 * (B - 1) + 1 + 1 = 2 * B := by omega
      have := Nat.count_succ Nat.Prime (2 * (B - 1) + 1)
      rw [hsucc, hcount, if_pos hlast_prime] at this
      omega
    rw [← hcount_last]
    exact Nat.nth_count hlast_prime
  -- For 1 ≤ k ≤ n, nth Prime k is odd and its odd index idx k lies in [1, B - 1]
  let idx (k : ℕ) : ℕ := (Nat.nth Nat.Prime k - 1) / 2
  have hidx_eq : ∀ k, 1 ≤ k → k ≤ n → 2 * idx k + 1 = Nat.nth Nat.Prime k := by
    intro k hk1 hkn
    have hp : (Nat.nth Nat.Prime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
    have hgt2 : 2 < Nat.nth Nat.Prime k := by
      rw [← Nat.nth_prime_zero_eq_two]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · dsimp [idx]; omega
  have hidx_ltB : ∀ k, 1 ≤ k → k ≤ n → idx k < B := by
    intro k hk1 hkn
    have := hidx_eq k hk1 hkn
    have := hnth_lt k hkn
    omega
  have hidx_bit : ∀ k, 1 ≤ k → k ≤ n → P.testBit (idx k) = true := by
    intro k hk1 hkn
    rw [hP_iff]
    refine ⟨hidx_ltB k hk1 hkn, ?_⟩
    rw [hidx_eq k hk1 hkn]
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  have hidx_strict : ∀ a b, 1 ≤ a → a < b → b ≤ n → idx a < idx b := by
    intro a b ha hab hb
    have h1 := hidx_eq a ha (by omega)
    have h2 := hidx_eq b (by omega) hb
    have hlt : Nat.nth Nat.Prime a < Nat.nth Nat.Prime b :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime hab
    omega
  -- Consecutive odd primes give NextBit with distance <= D
  have hidx_next : ∀ k, 1 ≤ k → k < n →
      NextBit P (idx k) (idx (k + 1) - idx k) ∧ idx (k + 1) - idx k ≤ D := by
    intro k hk1 hkn
    have hlt := hidx_strict k (k + 1) hk1 (Nat.lt_succ_self k) hkn
    have hnb : NextBit P (idx k) (idx (k + 1) - idx k) := by
      refine ⟨by omega, hidx_bit k hk1 (by omega), ?_, fun t ht1 ht2 => ?_⟩
      · have : idx k + (idx (k + 1) - idx k) = idx (k + 1) := by omega
        rw [this]; exact hidx_bit (k + 1) (by omega) hkn
      · cases hb : P.testBit (idx k + t)
        · rfl
        · exfalso
          have hp := ((hP_iff _).mp hb).2
          have hlo : Nat.nth Nat.Prime k < 2 * (idx k + t) + 1 := by
            have := hidx_eq k hk1 (by omega); omega
          have hhi : 2 * (idx k + t) + 1 < Nat.nth Nat.Prime (k + 1) := by
            have := hidx_eq (k + 1) (by omega) hkn; omega
          have hc1 : k < Nat.count Nat.Prime (2 * (idx k + t) + 1) := by
            conv_lhs => rw [← Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k]
            exact Nat.count_strict_mono (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k) hlo
          have hc2 : Nat.count Nat.Prime (2 * (idx k + t) + 1) < k + 1 := by
            by_contra hge
            have : Nat.nth Nat.Prime (k + 1) ≤ 2 * (idx k + t) + 1 := by
              rw [← Nat.nth_count hp]
              exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_of_not_lt hge)
            omega
          omega
    -- Since idx k < idx n = B - 1, r.1.testBit (idx k) = false, so some prime is within D!
    have hidx_ne_last : idx k ≠ B - 1 := by
      have h1 := hidx_eq k hk1 (by omega)
      have hltp : Nat.nth Nat.Prime k < Nat.nth Nat.Prime n :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime hkn
      rw [hnth_n] at hltp
      omega
    have hopen_false : r.1.testBit (idx k) = false := by
      rw [hopen, one_shiftLeft_eq_two_pow, Nat.testBit_two_pow, decide_eq_false hidx_ne_last.symm]
    have hleD : idx (k + 1) - idx k ≤ D := by
      by_contra hgtD
      have hall : ∀ t, 0 < t → t < 1 + D → P.testBit (idx k + t) = false := by
        intro t ht1 ht2
        exact hnb.2.2.2 t ht1 (by omega)
      have htrue := (hopen_iff (idx k)).mpr ⟨hidx_bit k hk1 (by omega), hall⟩
      rw [hopen_false] at htrue; exact Bool.false_ne_true htrue
    exact ⟨hnb, hleD⟩
  -- Every bit in incM or decM is < B <= 2^E
  have hinc_ltE : r.2.1 < 2 ^ (2 ^ E) := by
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    cases h : r.2.1.testBit j
    · rfl
    · exfalso
      obtain ⟨d1, d2, _, _, _, _, _, hnb2⟩ := (hinc_iff j).mp h
      have hjB := ((hP_iff j).mp hnb2.2.1).1
      omega
  have hdec_ltE : r.2.2 < 2 ^ (2 ^ E) := by
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    cases h : r.2.2.testBit j
    · rfl
    · exfalso
      obtain ⟨d1, d2, _, _, _, _, _, hnb2⟩ := (hdec_iff j).mp h
      have hjB := ((hP_iff j).mp hnb2.2.1).1
      omega
  -- Helper: any bit j in P equals idx k for a unique 1 <= k <= n
  have hex_idx : ∀ j, P.testBit j = true → ∃ k, 1 ≤ k ∧ k ≤ n ∧ idx k = j := by
    intro j hj
    obtain ⟨hjB, hjp⟩ := (hP_iff j).mp hj
    set k := Nat.count Nat.Prime (2 * j + 1)
    have hk_eq : Nat.nth Nat.Prime k = 2 * j + 1 := Nat.nth_count hjp
    have hk1 : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      rw [this, Nat.nth_prime_zero_eq_two] at hk_eq
      omega
    have hkn : k ≤ n := by
      have hlt : 2 * j + 1 < 2 * B := by omega
      have hkc : k < Nat.count Nat.Prime (2 * B) := by
        dsimp [k]
        exact Nat.count_strict_mono hjp hlt
      omega
    refine ⟨k, hk1, hkn, ?_⟩
    dsimp [idx]; rw [hk_eq]; omega
  -- Gap relation for k ∈ Icc 3 n:
  have hgap_twice : ∀ k, 2 ≤ k → k ≤ n →
      Nat.nth Nat.Prime k - Nat.nth Nat.Prime (k - 1) = 2 * (idx k - idx (k - 1)) := by
    intro k hk2 hkn
    have h1 := hidx_eq k (by omega) hkn
    have h2 := hidx_eq (k - 1) (by omega) (by omega)
    omega
  -- Bijection for increases on Icc 3 n
  have hcard_inc :
      ((Finset.Icc 3 n).filter (fun k =>
        Nat.nth Nat.Prime (k - 1) - Nat.nth Nat.Prime (k - 2) <
        Nat.nth Nat.Prime k - Nat.nth Nat.Prime (k - 1))).card = swarPopcount E r.2.1 := by
    rw [swarPopcount_eq_card E r.2.1 hinc_ltE]
    refine Finset.card_bij (fun k _ => idx (k - 1)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
      rcases hk with ⟨⟨hk3, hkn⟩, hlt_gap⟩
      have hltB := hidx_ltB (k - 1) (by omega) (by omega)
      refine ⟨lt_of_lt_of_le hltB hBE, (hinc_iff (idx (k - 1))).mpr ?_⟩
      obtain ⟨hnb1, hd1_le⟩ := hidx_next (k - 2) (by omega) (by omega)
      obtain ⟨hnb2, hd2_le⟩ := hidx_next (k - 1) (by omega) (by omega)
      have hsub1 : k - 2 + 1 = k - 1 := by omega
      have hsub2 : k - 1 + 1 = k := by omega
      rw [hsub1] at hnb1 hd1_le
      rw [hsub2] at hnb2 hd2_le
      have h1 := hgap_twice (k - 1) (by omega) (by omega)
      have h2 := hgap_twice k (by omega) hkn
      have hkm2 : k - 1 - 1 = k - 2 := by omega
      rw [hkm2] at h1
      have hd_lt : idx (k - 1) - idx (k - 2) < idx k - idx (k - 1) := by omega
      have hle_j : idx (k - 1) - idx (k - 2) ≤ idx (k - 1) := Nat.sub_le _ _
      have hj_sub : idx (k - 1) - (idx (k - 1) - idx (k - 2)) = idx (k - 2) := by
        have := hidx_strict (k - 2) (k - 1) (by omega) (by omega) (by omega)
        omega
      refine ⟨idx (k - 1) - idx (k - 2), idx k - idx (k - 1), hnb1.1, hd_lt, by omega, hle_j, ?_, hnb2⟩
      rwa [hj_sub]
    · intro a ha b hb heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hidx_strict (a - 1) (b - 1) (by omega) (by omega) (by omega); omega
      · have := hidx_strict (b - 1) (a - 1) (by omega) (by omega) (by omega); omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨d1, d2, hd1_pos, hd_lt, _, hle_j, hnb1, hnb2⟩ := (hinc_iff j).mp hj.2
      obtain ⟨m, hm1, hmn, rfl⟩ := hex_idx j hnb2.2.1
      have hm_gt1 : 1 < m := by
        by_contra hle1
        have hmEq : m = 1 := by omega
        subst hmEq
        have hidx1 : idx 1 = 1 := by
          dsimp [idx]; rw [Nat.nth_prime_one_eq_three]
        have hprev0 : idx 1 - d1 = 0 := by omega
        have h0 := hnb1.2.1
        rw [hprev0, hP_iff] at h0
        exact (by decide : ¬ Nat.Prime 1) h0.2
      have hm_ltn : m < n := by
        by_contra hge
        have hmEq : m = n := by omega
        subst m
        have hidxn : idx n = B - 1 := by dsimp [idx]; rw [hnth_n]; omega
        have hbig := ((hP_iff _).mp hnb2.2.2.1).1
        omega
      refine ⟨m + 1, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨hnb1_true, _⟩ := hidx_next (m - 1) (by omega) (by omega)
      obtain ⟨hnb2_true, _⟩ := hidx_next m hm1 hm_ltn
      have hsub1 : m - 1 + 1 = m := by omega
      rw [hsub1] at hnb1_true
      have hd2_eq : d2 = idx (m + 1) - idx m := hnb2.unique hnb2_true
      have hd1_eq : d1 = idx m - idx (m - 1) := by
        have hsum1 : idx m - d1 + d1 = idx m := by omega
        have hsum2 : idx (m - 1) + (idx m - idx (m - 1)) = idx m := by
          have := hidx_strict (m - 1) m (by omega) (by omega) hmn; omega
        exact (hnb1.unique_left hnb1_true (by omega)).2
      have h1 := hgap_twice m (by omega) hmn
      have h2 := hgap_twice (m + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h2 ⊢
      have hsub2 : m + 1 - 2 = m - 1 := by omega
      rw [hsub2]
      omega
  -- Bijection for decreases on Icc 3 n
  have hcard_dec :
      ((Finset.Icc 3 n).filter (fun k =>
        Nat.nth Nat.Prime k - Nat.nth Nat.Prime (k - 1) <
        Nat.nth Nat.Prime (k - 1) - Nat.nth Nat.Prime (k - 2))).card = swarPopcount E r.2.2 := by
    rw [swarPopcount_eq_card E r.2.2 hdec_ltE]
    refine Finset.card_bij (fun k _ => idx (k - 1)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
      rcases hk with ⟨⟨hk3, hkn⟩, hlt_gap⟩
      have hltB := hidx_ltB (k - 1) (by omega) (by omega)
      refine ⟨lt_of_lt_of_le hltB hBE, (hdec_iff (idx (k - 1))).mpr ?_⟩
      obtain ⟨hnb1, hd1_le⟩ := hidx_next (k - 2) (by omega) (by omega)
      obtain ⟨hnb2, hd2_le⟩ := hidx_next (k - 1) (by omega) (by omega)
      have hsub1 : k - 2 + 1 = k - 1 := by omega
      have hsub2 : k - 1 + 1 = k := by omega
      rw [hsub1] at hnb1 hd1_le
      rw [hsub2] at hnb2 hd2_le
      have h1 := hgap_twice (k - 1) (by omega) (by omega)
      have h2 := hgap_twice k (by omega) hkn
      have hkm2 : k - 1 - 1 = k - 2 := by omega
      rw [hkm2] at h1
      have hd_lt : idx k - idx (k - 1) < idx (k - 1) - idx (k - 2) := by omega
      have hle_j : idx (k - 1) - idx (k - 2) ≤ idx (k - 1) := Nat.sub_le _ _
      have hj_sub : idx (k - 1) - (idx (k - 1) - idx (k - 2)) = idx (k - 2) := by
        have := hidx_strict (k - 2) (k - 1) (by omega) (by omega) (by omega)
        omega
      refine ⟨idx (k - 1) - idx (k - 2), idx k - idx (k - 1), hnb2.1, hd_lt, by omega, hle_j, ?_, hnb2⟩
      rwa [hj_sub]
    · intro a ha b hb heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hidx_strict (a - 1) (b - 1) (by omega) (by omega) (by omega); omega
      · have := hidx_strict (b - 1) (a - 1) (by omega) (by omega) (by omega); omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨d1, d2, hd2_pos, hd_lt, _, hle_j, hnb1, hnb2⟩ := (hdec_iff j).mp hj.2
      obtain ⟨m, hm1, hmn, rfl⟩ := hex_idx j hnb2.2.1
      have hm_gt1 : 1 < m := by
        by_contra hle1
        have hmEq : m = 1 := by omega
        subst hmEq
        have hidx1 : idx 1 = 1 := by
          dsimp [idx]; rw [Nat.nth_prime_one_eq_three]
        have hprev0 : idx 1 - d1 = 0 := by omega
        have h0 := hnb1.2.1
        rw [hprev0, hP_iff] at h0
        exact (by decide : ¬ Nat.Prime 1) h0.2
      have hm_ltn : m < n := by
        by_contra hge
        have hmEq : m = n := by omega
        subst m
        have hidxn : idx n = B - 1 := by dsimp [idx]; rw [hnth_n]; omega
        have hbig := ((hP_iff _).mp hnb2.2.2.1).1
        omega
      refine ⟨m + 1, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨hnb1_true, _⟩ := hidx_next (m - 1) (by omega) (by omega)
      obtain ⟨hnb2_true, _⟩ := hidx_next m hm1 hm_ltn
      have hsub1 : m - 1 + 1 = m := by omega
      rw [hsub1] at hnb1_true
      have hd2_eq : d2 = idx (m + 1) - idx m := hnb2.unique hnb2_true
      have hd1_eq : d1 = idx m - idx (m - 1) := by
        have hsum1 : idx m - d1 + d1 = idx m := by omega
        have hsum2 : idx (m - 1) + (idx m - idx (m - 1)) = idx m := by
          have := hidx_strict (m - 1) m (by omega) (by omega) hmn; omega
        exact (hnb1.unique_left hnb1_true (by omega)).2
      have h1 := hgap_twice m (by omega) hmn
      have h2 := hgap_twice (m + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h2 ⊢
      have hsub2 : m + 1 - 2 = m - 1 := by omega
      rw [hsub2]
      omega
  -- Split Icc 2 n into {2} and Icc 3 n
  have hIcc : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hk2 : (((Nat.nth Nat.Prime 2 - Nat.nth Nat.Prime (2 - 1) : ℕ) : ℤ) -
      ((Nat.nth Nat.Prime (2 - 1) - Nat.nth Nat.Prime (2 - 2) : ℕ) : ℤ)).sign = 1 := by
    rw [show 2 - 1 = 1 by rfl, show 2 - 2 = 0 by rfl,
      Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
    decide
  rw [hk2]
  -- Evaluate sum over Icc 3 n as card(inc) - card(dec)
  have hsum_split :
      ∑ k ∈ Finset.Icc 3 n,
        (((Nat.nth Nat.Prime k - Nat.nth Nat.Prime (k - 1) : ℕ) : ℤ) -
          ((Nat.nth Nat.Prime (k - 1) - Nat.nth Nat.Prime (k - 2) : ℕ) : ℤ)).sign =
      (((Finset.Icc 3 n).filter (fun k =>
          Nat.nth Nat.Prime (k - 1) - Nat.nth Nat.Prime (k - 2) <
          Nat.nth Nat.Prime k - Nat.nth Nat.Prime (k - 1))).card : ℤ) -
      (((Finset.Icc 3 n).filter (fun k =>
          Nat.nth Nat.Prime k - Nat.nth Nat.Prime (k - 1) <
          Nat.nth Nat.Prime (k - 1) - Nat.nth Nat.Prime (k - 2))).card : ℤ) := by
    have hterm : ∀ k ∈ Finset.Icc 3 n,
        (((Nat.nth Nat.Prime k - Nat.nth Nat.Prime (k - 1) : ℕ) : ℤ) -
          ((Nat.nth Nat.Prime (k - 1) - Nat.nth Nat.Prime (k - 2) : ℕ) : ℤ)).sign =
        (if Nat.nth Nat.Prime (k - 1) - Nat.nth Nat.Prime (k - 2) <
            Nat.nth Nat.Prime k - Nat.nth Nat.Prime (k - 1) then (1 : ℤ) else 0) -
        (if Nat.nth Nat.Prime k - Nat.nth Nat.Prime (k - 1) <
            Nat.nth Nat.Prime (k - 1) - Nat.nth Nat.Prime (k - 2) then (1 : ℤ) else 0) := by
      intro k _
      set g1 := Nat.nth Nat.Prime (k - 1) - Nat.nth Nat.Prime (k - 2)
      set g2 := Nat.nth Nat.Prime k - Nat.nth Nat.Prime (k - 1)
      rcases lt_trichotomy g1 g2 with hlt | heq | hgt
      · have hpos : (0 : ℤ) < (g2 : ℤ) - (g1 : ℤ) := by omega
        rw [Int.sign_eq_one_of_pos hpos, if_pos hlt, if_neg (not_lt_of_gt hlt)]; ring
      · rw [heq, sub_self, Int.sign_zero, if_neg (lt_irrefl _)]; ring
      · have hneg : (g2 : ℤ) - (g1 : ℤ) < 0 := by omega
        rw [Int.sign_eq_neg_one_of_neg hneg, if_neg (not_lt_of_gt hgt), if_pos hgt]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  rw [hsum_split, hcard_inc, hcard_dec]
  omega

end PrimeGapBitmask
