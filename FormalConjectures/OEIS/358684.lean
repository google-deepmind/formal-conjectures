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
meta import Mathlib.NumberTheory.Fermat

/-!
# Factor bounds for Fermat numbers

$a(n)$ is the minimum integer $k$ such that the smallest prime factor of the
$n$-th Fermat number exceeds $2^{2^n - k}$.

*References:*
- [A358684](https://oeis.org/A358684)
- [SA22](https://doi.org/10.26493/2590-9770.1473.ec5) Lorenzo Sauras-Altuzarra, *Some properties of the factors of Fermat numbers*, Art Discrete Appl. Math. (2022).
-/

@[expose] public section


namespace OeisA358684

open Nat

/--
A358684: $a(n)$ is the minimum integer $k$ such that the smallest prime factor of the $n$-th Fermat
number exceeds $2^{2^n - k}$.
Let $F_n = 2^{2^n} + 1$ be the $n$-th Fermat number, and $P_n$ be its smallest prime factor.
The definition of $a(n)$ is equivalent to the closed form:
$$a(n) = 2^n - \lfloor \log_2(P_n) \rfloor$$
where $P_n = \operatorname{minFac}(\operatorname{fermatNumber} n)$.
The subtraction is defined in $\mathbb{N}$ and is safe
 since $P_n \le F_n$, implying $\log_2 P_n < 2^n$.
-/
def a (n : ℕ) : ℕ :=
  letI pn := minFac (fermatNumber n)
  (2 ^ n) - (log2 pn)

/--
The "original" definition: $a'(n)$ is the minimum $k$ such that $P_n > 2^{2^n - k}$.
We use `Nat.find` which returns the smallest natural number satisfying a predicate.
-/
noncomputable def a' (n : ℕ) : ℕ :=
  letI Pn := minFac (fermatNumber n)
  Nat.find (show ∃ k, Pn > 2 ^ (2 ^ n - k) from by
    use 2^n
    simp only [tsub_self, pow_zero]
    simp [Pn]
    unfold Nat.fermatNumber
    exact (Nat.minFac_prime (by norm_num)).one_lt
  )


/--
The log2 of the smallest prime factor of $F_n$ is at most $2^n$.
-/
@[category textbook, AMS 11]
private lemma log2_minFac_le (n : ℕ) : log2 (fermatNumber n).minFac ≤ 2^n := by
  rw [log2_eq_log_two]
  refine (log_mono_right (minFac_le (by rw [fermatNumber]; norm_num))).trans_eq ?_
  rw [fermatNumber, log_eq_of_pow_le_of_lt_pow (le_add_right _ _)]
  rw [pow_succ, mul_two]
  gcongr
  exact one_lt_pow (by norm_num) (by norm_num)

/--
The minimization definition is equivalent to the closed form.
-/
@[category API, AMS 11]
theorem a_equiv_a' (n : ℕ) : a n = a' n := by
  unfold a a'; set Pn := (fermatNumber n).minFac
  rw [Eq.comm, Nat.find_eq_iff]
  constructor
  · rw [tsub_tsub_cancel_of_le (log2_minFac_le n), log2_eq_log_two]
    refine lt_of_le_of_ne (pow_log_le_self 2 (Nat.Prime.ne_zero (minFac_prime ?_))) fun h => ?_
    · rw [fermatNumber]
      norm_num
    · have hPn : Pn.Prime := minFac_prime (by rw [fermatNumber]; norm_num)
      have hnz := log2_eq_log_two ▸ (Nat.log_pos one_lt_two hPn.two_le).ne'
      refine (Nat.not_even_iff_odd.mpr <| (odd_pow_iff hnz).mp ?_) even_two
      rw [log2_eq_log_two, h]
      exact Odd.of_dvd_nat (odd_fermatNumber n) (minFac_dvd _)
  · intro m hm; simp only [not_lt]
    rw [lt_tsub_iff_left] at hm
    rw [log2_eq_log_two] at hm
    refine (lt_pow_succ_log_self (b:=2) (by norm_num) _).le.trans ?_
    apply Nat.pow_le_pow_right (by norm_num)
    apply le_tsub_of_add_le_right
    have := succ_le_of_lt hm
    omega

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by norm_num [a]; simp [log2_def]

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by norm_num [a]; simp [log2_def]

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by norm_num [a]; simp [log2_def]

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by
  unfold a Nat.fermatNumber
  norm_num
  decide

@[category test, AMS 11]
theorem a_4 : a 4 = 0 := by
  unfold a Nat.fermatNumber
  norm_num
  decide

@[category test, AMS 11]
theorem a_5 : a 5 = 23 := by
  unfold a Nat.fermatNumber
  norm_num
  decide

@[category test, AMS 11]
theorem a_6 : a 6 = 46 := by
  decide +native

@[category API, AMS 11]
private lemma prime_of_pocklington {n r : ℕ} {c inv : ZMod n} (hn : 1 < n) (hr : r.Prime)
    (hlt : n < r ^ 2) (h1 : c ^ r = 1) (h2 : inv * (c - 1) = 1) : n.Prime := by
  by_contra hnp
  have hd := minFac_prime hn.ne'
  have : Fact n.minFac.Prime := ⟨hd⟩
  let f := ZMod.castHom (minFac_dvd n) (ZMod n.minFac)
  have hbr : f c ^ r = 1 := by rw [← map_pow, h1, map_one]
  have hb1 : f c ≠ 1 := fun hb ↦ by simpa [hb] using congrArg f h2
  have hb0 : f c ≠ 0 := fun hb ↦ by simp [hb, hr.ne_zero] at hbr
  have hord : orderOf (f c) = r :=
    (hr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hbr)).resolve_left
      (mt orderOf_eq_one_iff.mp hb1)
  have hdvd : r ∣ n.minFac - 1 :=
    hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb0)
  have h1 := hd.one_lt
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) hdvd
  have hsq := minFac_sq_le_self (by omega) hnp
  have := Nat.pow_lt_pow_left (show r < n.minFac by omega) two_ne_zero
  omega

@[category test, AMS 11]
theorem a_7 : a 7 = 73 := by
  have hp1896229 : (1896229 : ℕ).Prime := by norm_num
  have hp18533742247 : (18533742247 : ℕ).Prime :=
    prime_of_pocklington (r := 1896229) (c := 3936126951) (inv := 4089453537)
      (by norm_num) hp1896229 (by norm_num) (by reduce_mod_char) (by reduce_mod_char)
  have hp116503103764643 : (116503103764643 : ℕ).Prime :=
    prime_of_pocklington (r := 18533742247) (c := 65489195555553) (inv := 32373520400191)
      (by norm_num) hp18533742247 (by norm_num) (by reduce_mod_char) (by reduce_mod_char)
  have hp : (59649589127497217 : ℕ).Prime :=
    prime_of_pocklington (r := 116503103764643) (c := 20416608684428934)
      (inv := 43743525867542222) (by norm_num) hp116503103764643 (by norm_num)
      (by reduce_mod_char) (by reduce_mod_char)
  have hp55515497 : (55515497 : ℕ).Prime := by norm_num
  have hp733803839347 : (733803839347 : ℕ).Prime :=
    prime_of_pocklington (r := 55515497) (c := 232562832822) (inv := 342549598686)
      (by norm_num) hp55515497 (by norm_num) (by reduce_mod_char) (by reduce_mod_char)
  have hq : (5704689200685129054721 : ℕ).Prime :=
    prime_of_pocklington (r := 733803839347) (c := 2500924644267550558592)
      (inv := 1876121716088729075318) (by norm_num) hp733803839347 (by norm_num)
      (by reduce_mod_char) (by reduce_mod_char)
  have hfac : fermatNumber 7 = 59649589127497217 * 5704689200685129054721 := by
    unfold fermatNumber; norm_num
  have hmin : (fermatNumber 7).minFac = 59649589127497217 := by
    rw [hfac]
    have hmp : (59649589127497217 * 5704689200685129054721).minFac.Prime :=
      minFac_prime (by norm_num)
    rcases hmp.dvd_mul.mp (minFac_dvd _) with h | h
    · exact ((hp.dvd_iff_eq hmp.ne_one).mp h).symm
    · have h1 := ((hq.dvd_iff_eq hmp.ne_one).mp h).symm
      have h2 := minFac_le_of_dvd hp.two_le
        (dvd_mul_right 59649589127497217 5704689200685129054721)
      rw [h1] at h2
      norm_num at h2
  rw [a, hmin, log2_eq_log_two]
  have hlog : Nat.log 2 59649589127497217 = 55 :=
    log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  rw [hlog]
  norm_num

/--
Conjecture: the dyadic valuation of A93179(n) - 1 does not exceed 2^n - a(n).

A93179(n) is minFac(fermatNumber n), the smallest prime factor of the n-th Fermat number.
The conjecture states that if $P_n$ is the smallest prime factor of the $n$-th Fermat number,
then $\nu_2(P_n - 1) \le 2^n - a(n)$.
Substituting the definition of $a(n)$, this is equivalent to $\nu_2(P_n - 1) \le \lfloor \log_2(P_n) \rfloor$.

This is Conjecture 3.4 in [SA22].
-/
@[category research solved, AMS 11]
theorem oeis_358684_conjecture_0 (n : ℕ) :
    padicValNat 2 (minFac (fermatNumber n) - 1) ≤ 2 ^ n - a n := by
  delta fermatNumber and a
  rw [Nat.sub_sub_self]
  · rw [Nat.log2_eq_log_two]
    apply Nat.le_log_of_pow_le (by decide)
    refine le_trans ?_ <| sub_le _ 1
    apply Nat.ordProj_le 2
    exact Nat.sub_ne_zero_of_lt (Nat.minFac_prime (by norm_num)).one_lt
  · rw [Nat.log2_eq_log_two]
    have : (2 ^ 2 ^ n) + 1 < 2 ^ ((2 ^ n) + 1) := by
      simp [pow_add, mul_two]
    refine Nat.le_of_lt_succ <| (2).log_lt_of_lt_pow ?_ ?_
    · exact Nat.minFac_pos _|>.ne'
    · exact (Nat.minFac_le (by bound)).trans_lt this

end OeisA358684
