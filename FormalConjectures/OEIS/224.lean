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
# Number of squares $\bmod n$

The number of squares modulo $n$.
This is the cardinality of the set $\{k^2 \bmod n \mid k \in \{0, 1, \dots, n-1\}\}$.

*References:*
- [A000224](https://oeis.org/A000224)
- [Proof and exact-arithmetic verifier for the prime-factor variants](
  https://github.com/raidwaleed/formal-conjectures/tree/99f552ae28300d391e573b6427ece7bd65e4be3a/research/ordowski-224)
-/

@[expose] public section

namespace OeisA224

/-- The number of squares modulo $n$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    Finset.card ((Finset.range n).image (fun k : ℕ => k ^ 2 % n))

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide

private def squareResidues (n : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.image (fun x : ZMod n ↦ x ^ 2)

/-- Counting squares on `ZMod n` gives the same value as counting their least residues. -/
@[category API, AMS 11]
private theorem a_eq_card_squareResidues (n : ℕ) [NeZero n] :
    a n = (squareResidues n).card := by
  rw [a, if_neg (NeZero.ne n), ← Finset.card_image_of_injective _ (ZMod.val_injective n)]
  congr 1
  ext k
  constructor
  · intro hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_image.mpr ⟨(i : ZMod n) ^ 2, ?_, ?_⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rw [← Nat.cast_pow, ZMod.val_natCast]
  · intro hk
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨x.val, Finset.mem_range.mpr x.val_lt, ?_⟩
    rw [← ZMod.val_natCast n, Nat.cast_pow, ZMod.natCast_zmod_val]

/-- The number of square residues is multiplicative for coprime positive moduli. -/
@[category API, AMS 11]
theorem a_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    a (m * n) = a m * a n := by
  let _ : NeZero m := ⟨hm⟩
  let _ : NeZero n := ⟨hn⟩
  let _ : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  let e := ZMod.chineseRemainder h
  have he : (squareResidues (m * n)).map e.toEquiv.toEmbedding =
      squareResidues m ×ˢ squareResidues n := by
    ext z
    simp only [Finset.mem_map_equiv, squareResidues, Finset.mem_product, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht⟩
      have hz : (e t) ^ 2 = z := by
        calc
          _ = e (t ^ 2) := (map_pow e t 2).symm
          _ = e (e.symm z) := congrArg e ht
          _ = z := e.apply_symm_apply z
      exact ⟨⟨(e t).1, congrArg Prod.fst hz⟩, ⟨(e t).2, congrArg Prod.snd hz⟩⟩
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      refine ⟨e.symm (u, v), ?_⟩
      rw [← map_pow]
      exact congrArg e.symm (Prod.ext hu hv)
  simp only [a_eq_card_squareResidues, ← Finset.card_product]
  rw [← he, Finset.card_map]

/-- An odd prime has exactly $(p+1)/2$ square residues, including zero. -/
@[category API, AMS 11]
theorem two_mul_a_of_odd_prime {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    2 * a p = p + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let S := squareResidues p
  let roots (z : ZMod p) := (Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = z)).card
  have hzero : (0 : ZMod p) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hroots (z : ZMod p) (hz : z ∈ S) : roots z = if z = 0 then 1 else 2 := by
    have hchar : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp₂
    have hcount := quadraticChar_card_sqrts hchar z
    have hset : {x : ZMod p | x ^ 2 = z}.toFinset =
        Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = z) := by ext; simp
    rw [hset] at hcount
    change (roots z : ℤ) = quadraticChar (ZMod p) z + 1 at hcount
    by_cases hz₀ : z = 0
    · subst z
      simpa using hcount
    · obtain ⟨x, _, h⟩ := Finset.mem_image.mp hz
      have hs : IsSquare z := ⟨x, by simpa only [pow_two] using h.symm⟩
      rw [(quadraticChar_one_iff_isSquare hz₀).mpr hs] at hcount
      rw [if_neg hz₀]
      exact_mod_cast (show (roots z : ℤ) = 2 by simpa using hcount)
  have hsum : p = ∑ z ∈ S, roots z := by
    simpa only [Finset.card_univ, ZMod.card, S, squareResidues, roots] using
      Finset.card_eq_sum_card_image (fun x : ZMod p ↦ x ^ 2) Finset.univ
  have htail : (∑ z ∈ S.erase 0, roots z) = 2 * (S.erase 0).card := by
    calc
      _ = ∑ _z ∈ S.erase 0, (2 : ℕ) :=
        Finset.sum_congr rfl (fun z hz ↦ by
          rw [hroots z (Finset.mem_of_mem_erase hz), if_neg (Finset.ne_of_mem_erase hz)])
      _ = _ := by simp [Nat.mul_comm]
  rw [← Finset.insert_erase hzero, Finset.sum_insert (Finset.notMem_erase 0 S),
    hroots 0 hzero, if_pos rfl, htail] at hsum
  rw [a_eq_card_squareResidues]
  change 2 * S.card = p + 1
  have hcard := Finset.card_erase_add_one hzero
  omega

/-- The forward implication of Ordowski's conjecture holds for every odd prime. -/
@[category research solved, AMS 11]
theorem conjecture_of_odd_prime {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    p ^ 2 ≡ 1 [MOD a p * (a p - 1)] := by
  have hcount := two_mul_a_of_odd_prime hp hp₂
  let k := a p - 1
  have ha : a p = k + 1 := by dsimp [k]; have := hp.two_le; omega
  have hn : p = 2 * k + 1 := by omega
  symm
  apply (Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (pow_pos hp.pos 2))).2
  refine ⟨4, ?_⟩
  rw [ha, hn, Nat.add_sub_cancel]
  have h : (2 * k + 1) ^ 2 = (k + 1) * k * 4 + 1 := by ring
  rw [h, Nat.add_sub_cancel]

/-- The congruence in Ordowski's conjecture fails whenever the modulus `n` is even. -/
@[category research solved, AMS 11]
theorem not_conjecture_congruence_of_even {n : ℕ} (he : Even n) :
    ¬ n ^ 2 ≡ 1 [MOD a n * (a n - 1)] := by
  intro h
  have hdiv : 2 ∣ a n * (a n - 1) := by
    by_cases ha : a n % 2 = 0
    · exact dvd_mul_of_dvd_left (Nat.dvd_iff_mod_eq_zero.mpr ha) _
    · have hpred : (a n - 1) % 2 = 0 := by omega
      exact dvd_mul_of_dvd_right (Nat.dvd_iff_mod_eq_zero.mpr hpred) _
  have hn0 : n ≡ 0 [MOD 2] := (even_iff_two_dvd.mp he).modEq_zero_nat
  have h01 : (0 : ℕ) ≡ 1 [MOD 2] := by simpa using (hn0.pow 2).symm.trans (h.of_dvd hdiv)
  exact (by decide : ¬ (0 : ℕ) ≡ 1 [MOD 2]) h01

/-- If the quotient in Ordowski's congruence is a square $m^2>4$, then the factorization
$[m(2a(n)-1)-2n][m(2a(n)-1)+2n]=m^2-4$ bounds $n$ in terms of $m$. -/
@[category research solved, AMS 11]
theorem square_quotient_bound {n m : ℕ} (hn : 1 < n) (hm : 2 < m)
    (heq : n ^ 2 - 1 = a n * (a n - 1) * m ^ 2) : 2 * n ≤ m ^ 2 - 4 := by
  have hA : 1 ≤ a n := by
    rw [a, if_neg (by omega : n ≠ 0)]
    exact Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr (by omega), by simp⟩⟩
  have hnsq : 1 ≤ n ^ 2 := Nat.succ_le_of_lt (pow_pos (by omega) 2)
  have hmsq : 4 ≤ m ^ 2 := by
    simpa using Nat.pow_le_pow_left (show 2 ≤ m by omega) 2
  zify [hA, hnsq, hmsq] at heq ⊢
  let u : ℤ := (m : ℤ) * (2 * (a n : ℤ) - 1)
  let v : ℤ := 2 * (n : ℤ)
  have hfac : (u - v) * (u + v) = (m : ℤ) ^ 2 - 4 := by
    dsimp [u, v]
    linear_combination -4 * heq
  have hA' : (1 : ℤ) ≤ a n := by exact_mod_cast hA
  have hm' : (2 : ℤ) < m := by exact_mod_cast hm
  have hu : 0 ≤ u := mul_nonneg (by omega) (by omega)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hsum : 0 ≤ u + v := add_nonneg hu hv
  have hpositive : 0 < (u - v) * (u + v) := by
    rw [hfac]
    have h := mul_pos (show 0 < (m : ℤ) - 2 by omega) (show 0 < (m : ℤ) + 2 by omega)
    nlinarith only [h]
  have hdiff : 1 ≤ u - v := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by omega) hsum)) hpositive
  change v ≤ (m : ℤ) ^ 2 - 4
  calc
    v ≤ u + v := by omega
    _ = 1 * (u + v) := (one_mul _).symm
    _ ≤ (u - v) * (u + v) := mul_le_mul_of_nonneg_right hdiff hsum
    _ = _ := hfac

/--
$n^2 \equiv 1 \pmod{a(n)(a(n)-1)}$ if and only if $n$ is an odd prime.
- Thomas Ordowski, Jun 08 2017
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 1 < n) :
    (n.Prime ∧ n ≠ 2) ↔ n ^ 2 ≡ 1 [MOD a n * (a n - 1)] := by
  sorry

/-- Ordowski's conjecture holds when $n$ has at most two distinct prime factors.
The linked proof gives bounds on the primes and exponents and verifies the remaining cases
with exact arithmetic. -/
@[category research solved, AMS 11]
theorem conjecture.variants.at_most_two_prime_factors (n : ℕ) (hn : 1 < n)
    (hfactors : n.primeFactors.card ≤ 2) :
    (n.Prime ∧ n ≠ 2) ↔ n ^ 2 ≡ 1 [MOD a n * (a n - 1)] := by
  sorry

/-- For every fixed bound $k$ on the number of distinct prime factors, finitely many composite
numbers satisfy the congruence in Ordowski's conjecture. See the finiteness argument in the
linked proof. -/
@[category research solved, AMS 11]
theorem conjecture.variants.finite_composite_solutions (k : ℕ) :
    {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ n.primeFactors.card ≤ k ∧
      n ^ 2 ≡ 1 [MOD a n * (a n - 1)]}.Finite := by
  sorry

end OeisA224
