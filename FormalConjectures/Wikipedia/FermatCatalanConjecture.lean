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
public import FormalConjectures.Wikipedia.ABC

/-!
# Fermat-Catalan conjecture

*References:*
- [Wikipedia, Fermat–Catalan conjecture](https://en.wikipedia.org/wiki/Fermat%E2%80%93Catalan_conjecture)
- [Wa15] M. Waldschmidt, *Lecture on the $abc$ conjecture and some of its consequences*,
  in *Mathematics in the 21st Century*, Springer Proc. Math. Stat. **98**, Springer (2015),
  211–230.
-/

@[expose] public section

open scoped Function

namespace FermatCatalanConjecture

/--
The set of solutions to the Fermat-Catalan Conjecture, i.e. the
set of solutions $(a,b,c,m,n,k)$ to the equation $a^m + b^n = c^k$
where $\frac 1 m + \frac 1 n + \frac 1 k < 1$.
-/
def FermatCatalanSet' : Set (Fin 6 → ℕ) :=
    { f : Fin 6 → ℕ |
        (∀ i, 0 < f i) ∧
        (({0, 1, 2} : Set <| Fin 6).Pairwise (Nat.Coprime on f)) ∧
        (f 0) ^ (f 3) + (f 1) ^ (f 4) = (f 2) ^ (f 5) ∧
        ∑ i ∈ Finset.Icc 3 5, (1 / f i : ℝ) < 1 }

def FermatCatalanSet : Set (ℕ × ℕ × ℕ) :=
    (fun f => ((f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5))) '' FermatCatalanSet'

/-- The proposition that the Fermat-Catalan Conjecture is true. -/
def fermatCatalanConjecture : Prop :=
  FermatCatalanSet.Finite


/--
The **Fermat–Catalan conjecture** states that the equation
$a^m + b^n = c^k$ has only finitely many solutions $(a,b,c,m,n,k)$ with distinct triplets of values
$(a^m, b^n, c^k)$ where $a, b, c$ are positive coprime integers and $m, n, k$ are positive integers satisfying
$\frac 1 m + \frac 1 n + \frac 1 k < 1$.
-/
@[category research open, AMS 11]
theorem fermat_catalan : fermatCatalanConjecture := by
  sorry

/--
By the **Darmon-Granville** theorem,
for any fixed choice of positive integers m, n and k satisfying $\frac 1 m + \frac 1 n + \frac 1 k < 1$,
only finitely many coprime triples $(a, b, c)$ solving $a^m + b^n = c^k$ exist.
-/
@[category research solved, AMS 11]
theorem fermat_catalan.variants.darmon_granville
    (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (H : (1 / m : ℝ) + 1 / n + 1 / k < 1) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ a^m + b^n = c^k ∧
      Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c}.Finite := by
  sorry

@[category API, AMS 11]
private lemma one_div_anti {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    (1 : ℝ) / y ≤ 1 / x :=
  one_div_le_one_div_of_le (by exact_mod_cast hx : (0 : ℝ) < x)
    (by exact_mod_cast hxy : (x : ℝ) ≤ y)

/-- If $a \le b \le c$ are integers at least $1$ and $\tfrac{1}{a}+\tfrac{1}{b}+\tfrac{1}{c} < 1$,
then the sum is at most $\tfrac{41}{42}$. -/
@[category API, AMS 11]
private lemma invSum_le_sorted {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≤ b) (hbc : b ≤ c) (h : (1 : ℝ) / a + 1 / b + 1 / c < 1) :
    (1 : ℝ) / a + 1 / b + 1 / c ≤ 41 / 42 := by
  have ha1 : 2 ≤ a := by
    by_contra ha1
    have ha1' : a = 1 := by omega
    subst ha1'
    have hbpos : (0 : ℝ) < 1 / b := by positivity
    have hcpos : (0 : ℝ) < 1 / c := by positivity
    have hone : (1 : ℝ) / 1 = 1 := by norm_num
    linarith
  have hb2 : 2 ≤ b := ha1.trans hab
  rcases (by omega : a = 2 ∨ a = 3 ∨ 4 ≤ a) with rfl | rfl | ha4
  · have hb3 : 3 ≤ b := by
      by_contra hb3
      have : b = 2 := by omega
      subst this
      have hcpos : (0 : ℝ) ≤ 1 / c := by positivity
      have hone : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
      linarith
    rcases (by omega : b = 3 ∨ 4 ≤ b) with rfl | hb4
    · have hc3 : 3 ≤ c := hb3.trans hbc
      have hc7 : 7 ≤ c := by
        by_contra hc7
        have hc6 : c ≤ 6 := by omega
        interval_cases c <;> norm_num at h
      have h7 : (0 : ℕ) < 7 := by decide
      calc (1 : ℝ) / 2 + 1 / 3 + 1 / c ≤ 1 / 2 + 1 / 3 + 1 / 7 :=
          add_le_add_right (one_div_anti h7 hc7) (1 / 2 + 1 / 3)
        _ = 41 / 42 := by norm_num
    · by_cases hb5 : 5 ≤ b
      · have h5 : (0 : ℕ) < 5 := by decide
        calc (1 : ℝ) / 2 + 1 / b + 1 / c ≤ 1 / 2 + 1 / 5 + 1 / 5 :=
            add_le_add (add_le_add_right (one_div_anti h5 hb5) (1 / 2))
              (one_div_anti h5 (hb5.trans hbc))
          _ ≤ 41 / 42 := by norm_num
      · have hb4' : b = 4 := by omega
        subst hb4'
        have hc5 : 5 ≤ c := by
          by_contra hc5
          have : c = 4 := by omega
          subst this
          norm_num at h
        have h5 : (0 : ℕ) < 5 := by decide
        calc (1 : ℝ) / 2 + 1 / 4 + 1 / c ≤ 1 / 2 + 1 / 4 + 1 / 5 :=
            add_le_add_right (one_div_anti h5 hc5) (1 / 2 + 1 / 4)
          _ ≤ 41 / 42 := by norm_num
  · by_cases hb3 : b = 3
    · subst hb3
      have hc4 : 4 ≤ c := by
        by_contra hc4
        have : c = 3 := by omega
        subst this
        norm_num at h
      have h4 : (0 : ℕ) < 4 := by decide
      calc (1 : ℝ) / 3 + 1 / 3 + 1 / c ≤ 1 / 3 + 1 / 3 + 1 / 4 :=
          add_le_add_right (one_div_anti h4 hc4) (1 / 3 + 1 / 3)
        _ ≤ 41 / 42 := by norm_num
    · have hb4 : 4 ≤ b := by omega
      have h4 : (0 : ℕ) < 4 := by decide
      calc (1 : ℝ) / 3 + 1 / b + 1 / c ≤ 1 / 3 + 1 / 4 + 1 / 4 :=
          add_le_add (add_le_add_right (one_div_anti h4 hb4) (1 / 3))
            (one_div_anti h4 (hb4.trans hbc))
        _ ≤ 41 / 42 := by norm_num
  · have h4 : (0 : ℕ) < 4 := by decide
    calc (1 : ℝ) / a + 1 / b + 1 / c ≤ 1 / 4 + 1 / 4 + 1 / 4 :=
        add_le_add (add_le_add (one_div_anti h4 ha4) (one_div_anti h4 (ha4.trans hab)))
          (one_div_anti h4 (ha4.trans (hab.trans hbc)))
      _ ≤ 41 / 42 := by norm_num

/-- For positive integers with reciprocal sum strictly less than $1$, that sum is at most
$\tfrac{41}{42}$. -/
@[category API, AMS 11]
private lemma invSum_le {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (h : (1 : ℝ) / m + 1 / n + 1 / k < 1) :
    (1 : ℝ) / m + 1 / n + 1 / k ≤ 41 / 42 := by
  rcases le_total m n with hmn | hnm
  · rcases le_total n k with hnk | hkn
    · exact invSum_le_sorted hm hn hk hmn hnk h
    · rcases le_total m k with hmk | hkm
      · have h' : (1 : ℝ) / m + 1 / k + 1 / n < 1 := by
          convert h using 1
          ac_rfl
        have hle := invSum_le_sorted hm hk hn hmk hkn h'
        convert hle using 1
        ac_rfl
      · have h' : (1 : ℝ) / k + 1 / m + 1 / n < 1 := by
          convert h using 1
          ac_rfl
        have hle := invSum_le_sorted hk hm hn hkm hmn h'
        convert hle using 1
        ac_rfl
  · rcases le_total m k with hmk | hkm
    · have h' : (1 : ℝ) / n + 1 / m + 1 / k < 1 := by
        convert h using 1
        ac_rfl
      have hle := invSum_le_sorted hn hm hk hnm hmk h'
      convert hle using 1
      ac_rfl
    · rcases le_total n k with hnk | hkn
      · have h' : (1 : ℝ) / n + 1 / k + 1 / m < 1 := by
          convert h using 1
          ac_rfl
        have hle := invSum_le_sorted hn hk hm hnk hkm h'
        convert hle using 1
        ac_rfl
      · have h' : (1 : ℝ) / k + 1 / n + 1 / m < 1 := by
          convert h using 1
          ac_rfl
        have hle := invSum_le_sorted hk hn hm hkn hnm h'
        convert hle using 1
        ac_rfl

@[category API, AMS 11]
private lemma radical_le_self {n : ℕ} (hn : n ≠ 0) : ABC.radical n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) <| by
    simpa [ABC.radical] using Nat.prod_primeFactors_dvd n

@[category API, AMS 11]
private lemma radical_pow (n k : ℕ) (hk : k ≠ 0) : ABC.radical (n ^ k) = ABC.radical n := by
  simp [ABC.radical, Nat.primeFactors_pow n hk]

@[category API, AMS 11]
private lemma radical_mul {a b : ℕ} (h : Nat.Coprime a b) :
    ABC.radical (a * b) = ABC.radical a * ABC.radical b := by
  rw [ABC.radical, ABC.radical, ABC.radical, h.primeFactors_mul,
    Finset.prod_union h.disjoint_primeFactors]

@[category API, AMS 11]
private lemma radical_mul_mul {a b c : ℕ} (hab : Nat.Coprime a b) (hac : Nat.Coprime a c)
    (hbc : Nat.Coprime b c) :
    ABC.radical (a * b * c) = ABC.radical a * ABC.radical b * ABC.radical c := by
  have hmul : Nat.Coprime (a * b) c := (Nat.coprime_mul_iff_left).2 ⟨hac, hbc⟩
  rw [radical_mul hmul, radical_mul hab]

@[category API, AMS 11]
private lemma pairwise_coprime_triple {a b c : ℕ} (hab : Nat.Coprime a b) (hac : Nat.Coprime a c)
    (hbc : Nat.Coprime b c) : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact hab
  · exact hac
  · exact hab.symm
  · exact absurd rfl hxy
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact absurd rfl hxy

@[category API, AMS 11]
private lemma nat_lt_rpow_div {a C m : ℕ} (hm : 0 < m) (hA : a ^ m < C) :
    (a : ℝ) < (C : ℝ) ^ (1 / (m : ℝ)) := by
  by_contra! hle
  have hC0 : 0 < C := by omega
  have hCnonneg : (0 : ℝ) ≤ C := by exact_mod_cast hC0.le
  have hmul : (1 / (m : ℝ)) * (m : ℝ) = 1 := by field_simp
  have hpow : (C : ℝ) ≤ (a ^ m : ℝ) := by
    calc (C : ℝ)
        = (C : ℝ) ^ ((1 / (m : ℝ)) * (m : ℝ)) := by rw [hmul, Real.rpow_one]
      _ = ((C : ℝ) ^ (1 / (m : ℝ))) ^ (m : ℝ) := Real.rpow_mul hCnonneg _ _
      _ ≤ (a : ℝ) ^ (m : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hle (by positivity)
      _ = (a : ℝ) ^ m := Real.rpow_natCast _ _
      _ = (a ^ m : ℝ) := by norm_cast
  have hlt : (a ^ m : ℝ) < C := by exact_mod_cast hA
  linarith

@[category API, AMS 11]
private lemma nat_eq_rpow_div {c k : ℕ} (hc : 0 < c) (hk : 0 < k) :
    (c : ℝ) = (c ^ k : ℝ) ^ (1 / (k : ℝ)) := by
  have hmul : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
  calc (c : ℝ)
      = (c : ℝ) ^ ((k : ℝ) * (1 / (k : ℝ))) := by rw [hmul, Real.rpow_one]
    _ = ((c : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ)) := Real.rpow_mul (by positivity) _ _
    _ = ((c : ℝ) ^ k) ^ (1 / (k : ℝ)) := by rw [Real.rpow_natCast]
    _ = (c ^ k : ℝ) ^ (1 / (k : ℝ)) := by norm_cast

/--
The $abc$ conjecture implies the Fermat–Catalan conjecture.

A solution $a^m + b^n = c^k$, with positive pairwise coprime bases and
$\tfrac{1}{m} + \tfrac{1}{n} + \tfrac{1}{k} < 1$, gives an $abc$-triple of values
$(a^m, b^n, c^k)$. Every such reciprocal sum is at most $\tfrac{41}{42}$, so
$c^k > \operatorname{rad}(a^m b^n c^k)^{1 + 1/41}$. The triple therefore lies in the
finite exceptional set of `ABC.abc` at $\varepsilon = \tfrac{1}{41}$, and
`FermatCatalanSet` is finite.

Wikipedia records that the $abc$ conjecture implies this conjecture, citing Waldschmidt [Wa15].
-/
@[category research solved, AMS 11]
theorem fermat_catalan.variants.of_abc (habc : type_of% ABC.abc) : fermatCatalanConjecture := by
  rw [fermatCatalanConjecture]
  let ε : ℝ := 1 / 41
  have hε : 0 < ε := by norm_num [ε]
  have hεexp : 1 + ε = 42 / 41 := by norm_num [ε]
  refine Set.Finite.subset (habc ε hε) ?_
  intro t ht
  obtain ⟨f, hf, rfl⟩ := ht
  have hpos : ∀ i, 0 < f i := hf.1
  have hcop := hf.2.1
  have heq : f 0 ^ f 3 + f 1 ^ f 4 = f 2 ^ f 5 := hf.2.2.1
  have hsumI := hf.2.2.2
  have hsum : (1 : ℝ) / f 3 + 1 / f 4 + 1 / f 5 < 1 := by
    have hI : Finset.Icc (3 : Fin 6) 5 = {3, 4, 5} := by decide
    have hsum' : (1 : ℝ) / f 3 + ((1 : ℝ) / f 4 + 1 / f 5) < 1 := by
      simpa [hI, Finset.sum_insert, Finset.sum_singleton] using hsumI
    rwa [← add_assoc] at hsum'
  have h01 : Nat.Coprime (f 0) (f 1) :=
    hcop (by simp) (by simp) (by decide)
  have h02 : Nat.Coprime (f 0) (f 2) :=
    hcop (by simp) (by simp) (by decide)
  have h12 : Nat.Coprime (f 1) (f 2) :=
    hcop (by simp) (by simp) (by decide)
  set a : ℕ := f 0
  set b : ℕ := f 1
  set c : ℕ := f 2
  set m : ℕ := f 3
  set n : ℕ := f 4
  set k : ℕ := f 5
  have ha : 0 < a := hpos 0
  have hb : 0 < b := hpos 1
  have hc : 0 < c := hpos 2
  have hm : 0 < m := hpos 3
  have hn : 0 < n := hpos 4
  have hk : 0 < k := hpos 5
  set A : ℕ := a ^ m
  set B : ℕ := b ^ n
  set C : ℕ := c ^ k
  have hApos : 0 < A := Nat.pow_pos ha
  have hBpos : 0 < B := Nat.pow_pos hb
  have hCpos : 0 < C := Nat.pow_pos hc
  have hAB : Nat.Coprime A B := h01.pow m n
  have hAC : Nat.Coprime A C := h02.pow m k
  have hBC : Nat.Coprime B C := h12.pow n k
  have hltA : A < C := by omega
  have hltB : B < C := by omega
  have hσ : (1 : ℝ) / m + 1 / n + 1 / k ≤ 41 / 42 := invSum_le hm hn hk hsum
  have hprod : (a : ℝ) * b * c < (C : ℝ) ^ ((1 : ℝ) / m + 1 / n + 1 / k) := by
    have ha' : (a : ℝ) < (C : ℝ) ^ (1 / (m : ℝ)) := nat_lt_rpow_div hm hltA
    have hb' : (b : ℝ) < (C : ℝ) ^ (1 / (n : ℝ)) := nat_lt_rpow_div hn hltB
    have hc' : (c : ℝ) = (C : ℝ) ^ (1 / (k : ℝ)) := by
      have hc0 := nat_eq_rpow_div hc hk
      rwa [show (c ^ k : ℝ) = (C : ℝ) by norm_cast] at hc0
    have h1 : (a : ℝ) * b < (C : ℝ) ^ (1 / (m : ℝ)) * b :=
      mul_lt_mul_of_pos_right ha' (by positivity)
    have h2 : (a : ℝ) * b * c < (C : ℝ) ^ (1 / (m : ℝ)) * b * c :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    have h3 : (C : ℝ) ^ (1 / (m : ℝ)) * b < (C : ℝ) ^ (1 / (m : ℝ)) * (C : ℝ) ^ (1 / (n : ℝ)) :=
      mul_lt_mul_of_pos_left hb' (by positivity)
    have h4 : (C : ℝ) ^ (1 / (m : ℝ)) * b * c <
        (C : ℝ) ^ (1 / (m : ℝ)) * (C : ℝ) ^ (1 / (n : ℝ)) * c :=
      mul_lt_mul_of_pos_right h3 (by positivity)
    calc (a : ℝ) * b * c
        < (C : ℝ) ^ (1 / (m : ℝ)) * (C : ℝ) ^ (1 / (n : ℝ)) * c := h2.trans h4
      _ = (C : ℝ) ^ (1 / (m : ℝ)) * (C : ℝ) ^ (1 / (n : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) := by
          rw [hc']
      _ = (C : ℝ) ^ ((1 : ℝ) / m + 1 / n + 1 / k) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
  have hP : ((a : ℝ) * b * c) ^ ((42 : ℝ) / 41) < (C : ℝ) := by
    have hbase : ((a : ℝ) * b * c) ^ ((42 : ℝ) / 41) <
        ((C : ℝ) ^ ((1 : ℝ) / m + 1 / n + 1 / k)) ^ ((42 : ℝ) / 41) :=
      Real.rpow_lt_rpow (by positivity) hprod (by norm_num)
    have hexp : ((1 : ℝ) / m + 1 / n + 1 / k) * (42 / 41) ≤ 1 := by
      calc ((1 : ℝ) / m + 1 / n + 1 / k) * (42 / 41) ≤ (41 / 42) * (42 / 41) :=
          mul_le_mul_of_nonneg_right hσ (by norm_num : (0 : ℝ) ≤ 42 / 41)
        _ = 1 := by norm_num
    have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast (Nat.one_le_of_lt hCpos)
    calc ((a : ℝ) * b * c) ^ ((42 : ℝ) / 41)
        < ((C : ℝ) ^ ((1 : ℝ) / m + 1 / n + 1 / k)) ^ ((42 : ℝ) / 41) := hbase
      _ = (C : ℝ) ^ (((1 : ℝ) / m + 1 / n + 1 / k) * (42 / 41)) := by
          rw [← Real.rpow_mul (by positivity)]
      _ ≤ (C : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC1 hexp
      _ = C := Real.rpow_one _
  have hrad : ABC.radical (A * B * C) ≤ a * b * c := by
    have hpow : ABC.radical (A * B * C) =
        ABC.radical a * ABC.radical b * ABC.radical c := by
      rw [radical_mul_mul hAB hAC hBC, radical_pow a m hm.ne', radical_pow b n hn.ne',
        radical_pow c k hk.ne']
    rw [hpow]
    have hle := radical_mul_mul h01 h02 h12
    have hself : ABC.radical (a * b * c) ≤ a * b * c :=
      radical_le_self (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc.ne')
    -- `radical a * radical b * radical c = radical (a * b * c) ≤ a * b * c`
    rw [← hle]
    exact hself
  have hradR : (ABC.radical (A * B * C) : ℝ) ^ ((42 : ℝ) / 41) < C := by
    have hle : (ABC.radical (A * B * C) : ℝ) ≤ (a : ℝ) * b * c := by exact_mod_cast hrad
    exact (Real.rpow_le_rpow (by positivity) hle (by norm_num)).trans_lt hP
  refine ⟨hApos, hBpos, hCpos, pairwise_coprime_triple hAB hAC hBC, heq, ?_⟩
  rw [hεexp]
  exact hradR

end FermatCatalanConjecture
