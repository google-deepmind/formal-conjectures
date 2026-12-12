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
# Smallest deficient multiplier for non-deficiency

For $n \ge 2$, $a(n)$ is the smallest deficient number $k$ such that the product $k \cdot n$ is
non-deficient (i.e., perfect or abundant).

*References:*
- [A215926](https://oeis.org/A215926)
-/

@[expose] public section

namespace OeisA215926

/-- Smallest deficient number $k$ such that $k \cdot n$ is non-deficient (perfect or abundant). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | k.Deficient ∧ ((k * n).Perfect ∨ (k * n).Abundant)}

@[category test, AMS 11]
theorem a_2 : a 2 = 3 :=
  IsLeast.csInf_eq (by decide)

@[category test, AMS 11]
theorem a_3 : a 3 = 2 :=
  IsLeast.csInf_eq (by decide)

@[category test, AMS 11]
theorem a_4 : a 4 = 3 :=
  IsLeast.csInf_eq (by decide)

@[category test, AMS 11]
theorem a_5 : a 5 = 4 :=
  IsLeast.csInf_eq (by decide)

@[category test, AMS 11]
theorem a_6 : a 6 = 1 :=
  IsLeast.csInf_eq (by decide)

/-- The smallest prime strictly greater than $2^m$ ([A014210](https://oeis.org/A014210)). -/
noncomputable def nextPrimeTwoPow (m : ℕ) : ℕ :=
  sInf {p : ℕ | 2 ^ m < p ∧ p.Prime}

/--
Conjecture: For every $n \ge 2$, $a(n)$ is $1$, $3$, or a power of $2$.
-/
@[category research open, AMS 11]
theorem conjecture_1 (n : ℕ) (hn : 2 ≤ n) :
    a n = 1 ∨ a n = 3 ∨ (a n).isPowerOfTwo := by
  sorry

/--
Conjecture: The first occurrence of $2^m$ happens at [A014210](https://oeis.org/A014210)$(m)$.

We require $m \ge 1$ because for $m = 0$, the first occurrence of $2^0 = 1$ is at $n = 6$, whereas
$\mathrm{A014210}(0) = 2$ gives $a(2) = 3$.
-/
@[category research open, AMS 11]
theorem conjecture_2 (m : ℕ) (hm : 1 ≤ m) :
    IsLeast {n : ℕ | 2 ≤ n ∧ a n = 2 ^ m} (nextPrimeTwoPow m) := by
  sorry

@[category API, AMS 11]
private theorem sum_divisors_eq_proper_add_self {m : ℕ} (hm : 0 < m) :
    ∑ d ∈ m.divisors, d = (∑ d ∈ m.properDivisors, d) + m := by
  have hdiv : m.divisors = insert m m.properDivisors := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Nat.mem_properDivisors]
    constructor
    · rintro ⟨hd, _⟩
      rcases eq_or_lt_of_le (Nat.le_of_dvd hm hd) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hd, hlt⟩
    · rintro (h | ⟨hd, _⟩)
      · subst h
        exact ⟨dvd_refl _, Nat.ne_of_gt hm⟩
      · exact ⟨hd, Nat.ne_of_gt hm⟩
  have hnm : m ∉ m.properDivisors := by simp [Nat.mem_properDivisors]
  rw [hdiv, Finset.sum_insert hnm, add_comm]

@[category API, AMS 11]
private theorem nonDeficient_iff_two_mul_le_sum_divisors {m : ℕ} (hm : 0 < m) :
    (m.Perfect ∨ m.Abundant) ↔ 2 * m ≤ ∑ d ∈ m.divisors, d := by
  rw [sum_divisors_eq_proper_add_self hm, Nat.Perfect, Nat.Abundant]
  constructor
  · rintro (⟨heq, _⟩ | hlt) <;> omega
  · intro hle
    rcases eq_or_lt_of_le (show m ≤ ∑ d ∈ m.properDivisors, d by omega) with heq | hlt
    · exact Or.inl ⟨heq.symm, hm⟩
    · exact Or.inr hlt

@[category API, AMS 11]
private theorem not_nonDeficient_of_deficient {m : ℕ} (hdef : m.Deficient) :
    ¬ (m.Perfect ∨ m.Abundant) := by
  rw [Nat.Deficient] at hdef
  rintro (⟨heq, _⟩ | hlt)
  · omega
  · rw [Nat.Abundant] at hlt; omega

@[category API, AMS 11]
private theorem six_mul_nonDeficient {q : ℕ} (hq : 0 < q) :
    (6 * q).Perfect ∨ (6 * q).Abundant := by
  rw [nonDeficient_iff_two_mul_le_sum_divisors (by omega)]
  have hsub : ({q, 2 * q, 3 * q, 6 * q} : Finset ℕ) ⊆ (6 * q).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨⟨6, by ring⟩, by omega⟩
    · exact ⟨⟨3, by ring⟩, by omega⟩
    · exact ⟨⟨2, by ring⟩, by omega⟩
    · exact ⟨⟨1, by ring⟩, by omega⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  have h1 : q ∉ ({2 * q, 3 * q, 6 * q} : Finset ℕ) := by simp; omega
  have h2 : 2 * q ∉ ({3 * q, 6 * q} : Finset ℕ) := by simp; omega
  have h3 : 3 * q ∉ ({6 * q} : Finset ℕ) := by simp; omega
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton] at hle
  omega

/--
For every even `n ≥ 2`, `3` is deficient and `3 * n` is a multiple of `6` (hence non-deficient),
so `a n ∈ {1, 2, 3}`. Consequently, `conjecture_1` holds unconditionally for all even `n ≥ 2`.
-/
@[category research solved, AMS 11]
theorem conjecture_1.variants.even (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    a n = 1 ∨ a n = 3 ∨ (a n).isPowerOfTwo := by
  obtain ⟨q, hq_eq⟩ := heven
  have hq : 0 < q := by omega
  have h3mem : 3 ∈ {k : ℕ | k.Deficient ∧ ((k * n).Perfect ∨ (k * n).Abundant)} := by
    refine ⟨Nat.deficient_three, ?_⟩
    have hmul : 3 * n = 6 * q := by omega
    rw [hmul]
    exact six_mul_nonDeficient hq
  have hle3 : a n ≤ 3 := Nat.sInf_le h3mem
  have hmem : a n ∈ {k : ℕ | k.Deficient ∧ ((k * n).Perfect ∨ (k * n).Abundant)} :=
    Nat.sInf_mem ⟨3, h3mem⟩
  have hne0 : a n ≠ 0 := by
    intro h0
    rw [h0] at hmem
    exact Nat.not_deficient_zero hmem.1
  have hcases : a n = 1 ∨ a n = 2 ∨ a n = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · exact Or.inl h1
  · right; right; rw [h2]; decide
  · exact Or.inr (Or.inl h3)

/--
For every `k ≥ 1`, `a (2 ^ k) = 3`: both `1 * 2 ^ k` and `2 * 2 ^ k` are powers of `2`
(hence deficient), while `3 * 2 ^ k` is divisible by `6` (hence non-deficient).
-/
@[category research solved, AMS 11]
theorem conjecture_1.variants.two_pow (k : ℕ) (hk : 1 ≤ k) :
    a (2 ^ k) = 3 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨Nat.deficient_three, ?_⟩, ?_⟩
  · have hmul : 3 * 2 ^ k = 6 * 2 ^ (k - 1) := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
      omega
    rw [hmul]
    exact six_mul_nonDeficient (Nat.pow_pos (by decide))
  · intro m hm
    obtain ⟨hm_def, hm_nd⟩ := hm
    by_contra! hlt
    have hne0 : m ≠ 0 := by
      intro h0; rw [h0] at hm_def; exact Nat.not_deficient_zero hm_def
    have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl
    · rw [one_mul] at hm_nd
      exact not_nonDeficient_of_deficient (Nat.prime_two.deficient_pow) hm_nd
    · have hmul : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
      rw [hmul] at hm_nd
      exact not_nonDeficient_of_deficient (Nat.prime_two.deficient_pow) hm_nd

@[category API, AMS 11]
private theorem sum_divisors_two_pow (m : ℕ) :
    ∑ d ∈ (2 ^ m).divisors, d = 2 ^ (m + 1) - 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

/--
For any odd prime `p`, every deficient multiplier `k ≤ p / 2` satisfies `σ(k * p) < 2 * k * p`,
so `p / 2 < a p`.
-/
@[category research solved, AMS 11]
theorem a_prime_gt_half {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    p / 2 < a p := by
  have hex : {k : ℕ | k.Deficient ∧ ((k * p).Perfect ∨ (k * p).Abundant)}.Nonempty := by
    refine ⟨2 ^ p, Nat.prime_two.deficient_pow, ?_⟩
    have hpos : 0 < 2 ^ p * p := Nat.mul_pos (Nat.pow_pos (by decide)) hp.pos
    rw [nonDeficient_iff_two_mul_le_sum_divisors hpos]
    have hcop : (2 ^ p).Coprime p :=
      (hp.coprime_iff_not_dvd.mpr fun h => by
        have h2 : p ∣ 2 := hp.dvd_of_dvd_pow h
        have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
        omega).symm
    rw [Nat.Coprime.sum_divisors_mul hcop, sum_divisors_two_pow, hp.sum_divisors]
    have hlt : p < 2 ^ (p + 1) :=
      lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self p))
    have h1 : 1 ≤ 2 ^ (p + 1) := Nat.one_le_pow _ _ (by decide)
    have hmul2 : 2 * (2 ^ p * p) = 2 ^ (p + 1) * p := by rw [pow_succ']; ring
    rw [hmul2]
    zify [h1]
    nlinarith
  set k := a p
  have hmem : k.Deficient ∧ ((k * p).Perfect ∨ (k * p).Abundant) :=
    Nat.sInf_mem hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hmem
    exact Nat.not_deficient_zero hmem.1
  by_contra hle
  have hk_lt_p : k < p := by omega
  have hcop : k.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd hk_pos h; omega).symm
  have hnd := (nonDeficient_iff_two_mul_le_sum_divisors (Nat.mul_pos hk_pos hp.pos)).mp hmem.2
  rw [Nat.Coprime.sum_divisors_mul hcop, hp.sum_divisors] at hnd
  have hsig_k : ∑ d ∈ k.divisors, d ≤ 2 * k - 1 := by
    rw [sum_divisors_eq_proper_add_self hk_pos]
    have hdef : ∑ d ∈ k.properDivisors, d < k := hmem.1
    omega
  have hbound : (∑ d ∈ k.divisors, d) * (p + 1) ≤ (2 * k - 1) * (p + 1) :=
    Nat.mul_le_mul_right (p + 1) hsig_k
  have h2k : 2 * k ≤ p := by omega
  have h1 : 1 ≤ 2 * k := by omega
  zify [h1] at hnd hbound h2k
  nlinarith

/--
Sharp dyadic bounds toward `conjecture_2`: for every `m ≥ 1`, Bertrand's postulate implies
`2 ^ m < nextPrimeTwoPow m < 2 ^ (m + 1)`, yielding `2 ^ (m - 1) < a (nextPrimeTwoPow m) ≤ 2 ^ m`.
-/
@[category research solved, AMS 11]
theorem conjecture_2.variants.bounds (m : ℕ) (hm : 1 ≤ m) :
    2 ^ (m - 1) < a (nextPrimeTwoPow m) ∧ a (nextPrimeTwoPow m) ≤ 2 ^ m := by
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 ^ m) (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  have hex_p : {p : ℕ | 2 ^ m < p ∧ p.Prime}.Nonempty := ⟨q, hq_gt, hq_prime⟩
  set p := nextPrimeTwoPow m
  have hp_mem : 2 ^ m < p ∧ p.Prime := Nat.sInf_mem hex_p
  have hq_mem : q ∈ {p : ℕ | 2 ^ m < p ∧ p.Prime} := ⟨hq_gt, hq_prime⟩
  have hp_le : p ≤ 2 * 2 ^ m := le_trans (Nat.sInf_le hq_mem) hq_le
  have hp_lt : p < 2 ^ (m + 1) := by
    have h2 : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ']
    rw [h2] at hp_le
    refine lt_of_le_of_ne hp_le ?_
    intro heq
    have hdiv : 2 ∣ p := by rw [heq]; exact dvd_pow_self 2 (by omega)
    have h2m : 4 ≤ 2 ^ (m + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rcases hp_mem.2.eq_one_or_self_of_dvd 2 hdiv with h1 | h2eq <;> omega
  have hp3 : 3 ≤ p := by
    have h2m : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  constructor
  · have hhalf := a_prime_gt_half hp_mem.2 hp3
    have hpow : 2 * 2 ^ (m - 1) = 2 ^ m := by
      conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    omega
  · apply Nat.sInf_le
    refine ⟨Nat.prime_two.deficient_pow, ?_⟩
    have hpos : 0 < 2 ^ m * p := Nat.mul_pos (Nat.pow_pos (by decide)) hp_mem.2.pos
    rw [nonDeficient_iff_two_mul_le_sum_divisors hpos]
    have hcop : (2 ^ m).Coprime p :=
      (hp_mem.2.coprime_iff_not_dvd.mpr fun h => by
        have h2 : p ∣ 2 := hp_mem.2.dvd_of_dvd_pow h
        have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
        omega).symm
    rw [Nat.Coprime.sum_divisors_mul hcop, sum_divisors_two_pow, hp_mem.2.sum_divisors]
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
    have hmul2 : 2 * (2 ^ m * p) = 2 ^ (m + 1) * p := by rw [pow_succ']; ring
    rw [hmul2]
    zify [h1]
    nlinarith

end OeisA215926
