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
# Michon's Conjecture on Carmichael Multiples of Odd Cyclic Numbers

A positive integer $n$ is *cyclic* if $\gcd(n, \varphi(n)) = 1$; by Szele's theorem, this holds
exactly when every group of order $n$ is cyclic. Every divisor of a Carmichael number is an odd
cyclic number. Around 1980, G. P. Michon conjectured the converse: every odd cyclic number divides
some Carmichael number.

*References:*
- [Numericana: Carmichael Multiples of Odd Cyclic Numbers](https://www.numericana.com/data/crump.htm)
- [OEIS A003277](https://oeis.org/A003277)
-/

@[expose] public section

namespace MichonConjecture

/--
**Michon's conjecture.** Every odd cyclic number $n$ (that is, $n$ odd with
$\gcd(n, \varphi(n)) = 1$) divides some Carmichael number.
-/
@[category research open, AMS 11]
theorem michon_conjecture (n : ℕ) (hodd : Odd n) (hcyc : n.Coprime (Nat.totient n)) :
    ∃ m : ℕ, n ∣ m ∧ m.IsCarmichael := by
  sorry

@[category test, AMS 11]
theorem primeFactors_561 : (561 : ℕ).primeFactors = {3, 11, 17} := by
  have : (561 : ℕ) = 3 * 11 * 17 := by norm_num
  rw [this, Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  decide

@[category test, AMS 11]
theorem primeFactors_62745 : (62745 : ℕ).primeFactors = {3, 5, 47, 89} := by
  have : (62745 : ℕ) = 3 * 5 * 47 * 89 := by norm_num
  rw [this, Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  decide

@[category test, AMS 11]
theorem squarefree_561 : Squarefree 561 := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hd : p ∣ 561 := (dvd_mul_right p p).trans hdvd
  have hmem : p ∈ (561 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by norm_num⟩
  rw [primeFactors_561] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl <;> norm_num at hdvd

@[category test, AMS 11]
theorem squarefree_62745 : Squarefree 62745 := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hd : p ∣ 62745 := (dvd_mul_right p p).trans hdvd
  have hmem : p ∈ (62745 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by norm_num⟩
  rw [primeFactors_62745] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> norm_num at hdvd

@[category test, AMS 11]
theorem carm_561 : (561 : ℕ).IsCarmichael := by
  rw [Nat.isCarmichael_iff_korselt]
  refine ⟨by norm_num, by norm_num, squarefree_561, ?_⟩
  intro p hp hd
  have hmem : p ∈ (561 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by norm_num⟩
  rw [primeFactors_561] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl <;> norm_num

@[category test, AMS 11]
theorem carm_62745 : (62745 : ℕ).IsCarmichael := by
  rw [Nat.isCarmichael_iff_korselt]
  refine ⟨by norm_num, by norm_num, squarefree_62745, ?_⟩
  intro p hp hd
  have hmem : p ∈ (62745 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by norm_num⟩
  rw [primeFactors_62745] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> norm_num

/-- $15$ is an odd cyclic number. -/
@[category test, AMS 11]
theorem fifteen_odd_cyclic : Odd 15 ∧ Nat.Coprime 15 (Nat.totient 15) := by
  decide

/-- $15$ divides the Carmichael number $62745$. -/
@[category test, AMS 11]
theorem fifteen_dvd_carmichael : 15 ∣ 62745 ∧ (62745).IsCarmichael :=
  ⟨by decide, carm_62745⟩

/-- $33$ divides the Carmichael number $561$. -/
@[category test, AMS 11]
theorem thirty_three_dvd_carmichael : 33 ∣ 561 ∧ (561).IsCarmichael :=
  ⟨by decide, carm_561⟩

end MichonConjecture
