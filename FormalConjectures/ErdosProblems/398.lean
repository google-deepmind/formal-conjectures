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
# Erdős Problem 398

*References:*
- [erdosproblems.com/398](https://www.erdosproblems.com/398)
- [Wikipedia, Brocard's problem](https://en.wikipedia.org/wiki/Brocard%27s_problem)
- [Ov93] M. Overholt, *The Diophantine equation $n! + 1 = m^2$*, Bull. London Math. Soc.
  **25** (1993), no. 2, 104.
-/

@[expose] public section

open Nat

namespace Erdos398

/--
**Brocard's Problem**
Does $n! + 1 = m^2$ have integer solutions other than $n = 4, 5, 7$?
-/
@[category research open, question, AMS 11]
theorem erdos_398 : {n | ∃ m, n ! + 1 = m ^ 2} = {4, 5, 7} := by
  sorry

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
private lemma radical_factorial (n : ℕ) : ABC.radical (n !) = primorial n := by
  rw [ABC.radical, primorial_eq_prod_primesLE]
  congr 1
  ext p
  simp only [mem_primeFactors, mem_primesLE]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    exact ⟨hp.dvd_factorial.mp hdvd, hp⟩
  · rintro ⟨hle, hp⟩
    exact ⟨hp, hp.dvd_factorial.mpr hle, factorial_ne_zero n⟩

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
private lemma brocard_two_le {n m : ℕ} (h : n ! + 1 = m ^ 2) : 2 ≤ n := by
  by_contra hn
  have hn1 : n ≤ 1 := by omega
  interval_cases n
  · have hm2 : m ^ 2 = 2 := by simpa [factorial_zero] using h.symm
    match m with
    | 0 => simp at hm2
    | 1 => simp at hm2
    | m + 2 =>
      have hfour : (2 : ℕ) ^ 2 = 4 := by norm_num
      have : 4 ≤ (m + 2) ^ 2 := by
        rw [← hfour]
        exact Nat.pow_le_pow_left (by omega) 2
      omega
  · have hm2 : m ^ 2 = 2 := by simpa [factorial_one] using h.symm
    match m with
    | 0 => simp at hm2
    | 1 => simp at hm2
    | m + 2 =>
      have hfour : (2 : ℕ) ^ 2 = 4 := by norm_num
      have : 4 ≤ (m + 2) ^ 2 := by
        rw [← hfour]
        exact Nat.pow_le_pow_left (by omega) 2
      omega

@[category API, AMS 11]
private lemma factorial_lt_succ (t : ℕ) (ht : 1 ≤ t) : t ! < (t + 1)! := by
  calc t ! = 1 * t ! := by rw [one_mul]
    _ < (t + 1) * t ! := Nat.mul_lt_mul_of_pos_right (by omega) (factorial_pos t)
    _ = (t + 1)! := by rw [factorial_succ, Nat.mul_comm]

@[category API, AMS 11]
private lemma factorial_strict_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : a ! < b ! := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  clear hab
  induction k with
  | zero =>
    simpa using factorial_lt_succ a ha
  | succ k ih =>
    exact ih.trans (factorial_lt_succ (a + k + 1) (by omega))

@[category API, AMS 11]
private lemma finite_of_factorial_image {s : Set ℕ} (hs : s ⊆ {n | 2 ≤ n})
    (himg : (factorial '' s).Finite) : s.Finite := by
  have hinj : Set.InjOn factorial s := by
    intro a ha b hb hab
    have ha2 : 2 ≤ a := hs ha
    have hb2 : 2 ≤ b := hs hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd (factorial_strict_mono (by omega : 1 ≤ a) hlt) (not_lt_of_ge hab.ge)
    · rfl
    · exact absurd (factorial_strict_mono (by omega : 1 ≤ b) hgt) (not_lt_of_ge hab.le)
  exact Set.Finite.of_finite_image himg hinj

@[category API, AMS 11]
private lemma finite_factorial_lt_pow (c : ℕ) : {n | n ! < c ^ n}.Finite := by
  have hlt := Nat.eventually_pow_lt_factorial_sub c 0
  rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite] at hlt
  refine Set.Finite.subset hlt ?_
  intro n hn
  rw [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_ofPred_eq, Nat.sub_zero]
  exact not_lt_of_gt hn

/-- A solution outside the $abc$ exceptional set at $\varepsilon = \tfrac{1}{2}$ has $n!$ smaller
than $(4^6)^n$. -/
@[category API, AMS 11]
private lemma factorial_lt_of_not_exception {n m : ℕ} (h : n ! + 1 = m ^ 2)
    (hnot : ¬ (ABC.radical (1 * n ! * m ^ 2) : ℝ) ^ ((3 : ℝ) / 2) < (m : ℝ) ^ 2) :
    n ! < (4 ^ 6) ^ n := by
  have hcopSq : Coprime (n !) (m ^ 2) := by
    rw [← h, coprime_self_add_right]
    exact coprime_one_right _
  have hrad : ABC.radical (n ! * m ^ 2) ≤ 4 ^ n * m := by
    have hmul := radical_mul hcopSq
    rw [radical_pow m 2 (by decide), radical_factorial] at hmul
    rw [hmul]
    have hm0 : m ≠ 0 := by
      intro hm0
      simp [hm0] at h
    exact Nat.mul_le_mul (primorial_le_four_pow n) (radical_le_self hm0)
  have hle : (m : ℝ) ^ 2 ≤ ((4 : ℝ) ^ n * m) ^ ((3 : ℝ) / 2) := by
    have hradR : (ABC.radical (n ! * m ^ 2) : ℝ) ≤ (4 : ℝ) ^ n * m := by
      have hcast : (ABC.radical (n ! * m ^ 2) : ℝ) ≤ (4 ^ n * m : ℝ) := by exact_mod_cast hrad
      simpa using hcast
    have hnot' : (m : ℝ) ^ 2 ≤ (ABC.radical (1 * n ! * m ^ 2) : ℝ) ^ ((3 : ℝ) / 2) :=
      not_lt.mp hnot
    have hradEq : ABC.radical (1 * n ! * m ^ 2) = ABC.radical (n ! * m ^ 2) := by
      simp
    calc (m : ℝ) ^ 2
        ≤ (ABC.radical (n ! * m ^ 2) : ℝ) ^ ((3 : ℝ) / 2) := by simpa [hradEq] using hnot'
      _ ≤ ((4 : ℝ) ^ n * m) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hradR (by norm_num)
  have hmpos : (0 : ℝ) < m := by
    have hm0 : m ≠ 0 := by
      intro hm0
      simp [hm0] at h
    exact_mod_cast Nat.pos_of_ne_zero hm0
  have hhalf : (m : ℝ) ^ ((1 : ℝ) / 2) ≤ ((4 : ℝ) ^ n) ^ ((3 : ℝ) / 2) := by
    have hsplit : ((4 : ℝ) ^ n * m) ^ ((3 : ℝ) / 2) =
        ((4 : ℝ) ^ n) ^ ((3 : ℝ) / 2) * (m : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.mul_rpow (by positivity) (by positivity)
    rw [hsplit] at hle
    have hdiv : (m : ℝ) ^ 2 / (m : ℝ) ^ ((3 : ℝ) / 2) ≤ ((4 : ℝ) ^ n) ^ ((3 : ℝ) / 2) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hmpos _)).2 (by simpa [mul_comm] using hle)
    have hdiv' : (m : ℝ) ^ (2 : ℝ) / (m : ℝ) ^ ((3 : ℝ) / 2) ≤ ((4 : ℝ) ^ n) ^ ((3 : ℝ) / 2) := by
      simpa [Real.rpow_natCast] using hdiv
    rw [← Real.rpow_sub hmpos] at hdiv'
    simpa [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num] using hdiv'
  have hm_le : (m : ℝ) ≤ (4 : ℝ) ^ (3 * n) := by
    have hsq : ((m : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) ≤
        (((4 : ℝ) ^ n) ^ ((3 : ℝ) / 2)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hhalf (by norm_num)
    have hleft : ((m : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) = m := by
      rw [← Real.rpow_mul (by positivity), show ((1 : ℝ) / 2) * 2 = 1 by norm_num, Real.rpow_one]
    have hright : (((4 : ℝ) ^ n) ^ ((3 : ℝ) / 2)) ^ (2 : ℝ) =
        (4 : ℝ) ^ (3 * n) := by
      rw [← Real.rpow_natCast (4 : ℝ) n]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [show ((n : ℝ) * ((3 : ℝ) / 2) * 2) = ((3 * n : ℕ) : ℝ) by push_cast; ring]
      exact Real.rpow_natCast (4 : ℝ) (3 * n)
    rw [hleft, hright] at hsq
    exact hsq
  have hm_sq : (m : ℝ) ^ 2 ≤ (4 : ℝ) ^ (6 * n) := by
    have hmul := mul_le_mul hm_le hm_le (by positivity) (by positivity)
    have : (m : ℝ) * m ≤ (4 : ℝ) ^ (3 * n) * (4 : ℝ) ^ (3 * n) := hmul
    simpa [pow_two, ← Real.rpow_natCast, ← Real.rpow_add (by positivity : (0 : ℝ) < 4),
      show (3 * n : ℝ) + 3 * n = (6 * n : ℝ) by ring] using this
  have hnat : m ^ 2 ≤ 4 ^ (6 * n) := by exact_mod_cast hm_sq
  have : n ! + 1 ≤ 4 ^ (6 * n) := by simpa [h] using hnat
  have hpos : 0 < 4 ^ (6 * n) := Nat.pow_pos (by decide)
  have : n ! < 4 ^ (6 * n) := by omega
  simpa [pow_mul, Nat.pow_mul] using this

/--
Overholt [Ov93] proved that the $abc$ conjecture implies finiteness of the solutions of
$n! + 1 = m^2$. The argument applies `ABC.abc` at $\varepsilon = \tfrac{1}{2}$ to the coprime
triple $(1, n!, m^2)$. Outside the finite exceptional set,
$m^2 \le \operatorname{rad}(n! \, m^2)^{3/2}$. Since $\operatorname{rad}(n!) = n\# \le 4^n$,
this forces $n! < (4^6)^n$, which holds for only finitely many $n$.

Wikipedia records the same implication. The unconditional identification of the solution set is
`Erdos398.erdos_398`; this variant is only the finiteness that follows from $abc$.
-/
@[category research solved, AMS 11]
theorem erdos_398.variants.of_abc (habc : type_of% ABC.abc) :
    {n | ∃ m, n ! + 1 = m ^ 2}.Finite := by
  let ε : ℝ := 1 / 2
  have hε : 0 < ε := by norm_num [ε]
  have hεexp : 1 + ε = 3 / 2 := by norm_num [ε]
  let E : Set (ℕ × ℕ × ℕ) :=
    {(a, b, c) | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Coprime ∧
      a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c}
  have hE : E.Finite := by simpa [E, ε] using habc ε hε
  let S : Set ℕ := {n | ∃ m, n ! + 1 = m ^ 2}
  let bad : Set ℕ := {n | ∃ m, n ! + 1 = m ^ 2 ∧ (1, n !, m ^ 2) ∈ E}
  let good : Set ℕ := {n | ∃ m, n ! + 1 = m ^ 2 ∧ (1, n !, m ^ 2) ∉ E}
  have hbad_sub : bad ⊆ {n | 2 ≤ n} := by
    intro n ⟨m, hm, _⟩
    exact brocard_two_le hm
  have hbad_img : factorial '' bad ⊆ (fun t : ℕ × ℕ × ℕ => t.2.1) '' E := by
    rintro _ ⟨n, ⟨m, _, hmem⟩, rfl⟩
    exact ⟨(1, n !, m ^ 2), hmem, rfl⟩
  have hbad : bad.Finite :=
    finite_of_factorial_image hbad_sub ((hE.image _).subset hbad_img)
  have hgood_sub : good ⊆ {n | n ! < (4 ^ 6) ^ n} := by
    intro n ⟨m, hm, hnot⟩
    apply factorial_lt_of_not_exception hm
    intro hlt
    apply hnot
    have hcopSq : Coprime (n !) (m ^ 2) := by
      rw [← hm, coprime_self_add_right]
      exact coprime_one_right _
    refine ⟨by decide, factorial_pos n, ?_, ?_, ?_, ?_⟩
    · have hm0 : m ≠ 0 := by
        intro hm0
        simp [hm0] at hm
      exact Nat.pow_pos (Nat.pos_of_ne_zero hm0)
    · exact pairwise_coprime_triple (coprime_one_left _) (coprime_one_left _) hcopSq
    · simpa [Nat.add_comm] using hm
    · simpa [hεexp] using hlt
  have hgood : good.Finite := (finite_factorial_lt_pow (4 ^ 6)).subset hgood_sub
  have hunion : S ⊆ bad ∪ good := by
    intro n ⟨m, hm⟩
    by_cases hmem : (1, n !, m ^ 2) ∈ E
    · exact Or.inl ⟨m, hm, hmem⟩
    · exact Or.inr ⟨m, hm, hmem⟩
  exact (hbad.union hgood).subset hunion

end Erdos398
