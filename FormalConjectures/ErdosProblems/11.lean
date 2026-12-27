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
# Erdős Problem 11

*Reference:* [erdosproblems.com/11](https://www.erdosproblems.com/11)
-/

@[expose] public section

open Filter

namespace Erdos11

/--
Is every large odd integer $n$ the sum of a squarefree number and a power of 2?
-/
@[category research open, question, AMS 11]
theorem erdos_11 :
    ∀ᶠ n : ℕ in atTop, Odd n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  sorry

/--
Every odd $n > 1$ is the sum of a squarefree number and a power of 2. This is the form in
earlier versions of erdosproblems.com/11 and the hypothesis of [GrSo98]. It is stronger than
`erdos_11`, which asks only about large $n$: a single exception would refute it.
-/
@[category research open, AMS 11]
theorem erdos_11.variants.all_odd (n : ℕ) (hn : Odd n) (hn' : 1 < n) :
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  sorry

/-- The form for every odd $n > 1$ implies the form for large odd $n$. -/
@[category test, AMS 11]
theorem eventually_of_all_odd (H : type_of% erdos_11.variants.all_odd) :
    ∀ᶠ n : ℕ in atTop, Odd n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l :=
  eventually_atTop.2 ⟨2, fun n hn hodd => H n hodd (by omega)⟩

/--
Erdős often asked this under the weaker assumption that $n > 1$
is not divisible by 4.
-/
@[category research open, AMS 11]
theorem erdos_11.variants.not_four_dvd (n : ℕ) (hn : ¬ 4 ∣ n) (hn' : 1 < n) :
    ∃ k l : ℕ , Squarefree k ∧ n = k + 2^l := by
  sorry

/--
Is every odd $n > 1$ the sum of a squarefree number and two powers of 2?
-/
@[category research open, AMS 11]
theorem erdos_11.variants.two_pow_two (n : ℕ) (hn : Odd n) (hn' : 1 < n) :
    ∃ k l m : ℕ , Squarefree k ∧ n = k + 2^l + 2^m := by
  sorry

/--
Every odd $1 < n < 10^7$ is the sum of a squarefree number and a power of 2.
-/
@[category research solved, AMS 11]
theorem erdos_11.variants.finite_bound1 (n : ℕ) (hn : Odd n) (h : n < 10^7) (hn' : 1 < n) :
    ∃ k l : ℕ , Squarefree k ∧ n = k + 2^l := by
  -- Bit M - k marks positive multiples k of d in the binary expansion of 2^M / (2^d - 1).
  have mark {M j d : ℕ} (hj : j < M) (hd : 2 ≤ d) (hdiv : d ∣ M - j) :
      (2^M / (2^d - 1)).testBit j = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, Nat.mul_comm,
      ← Nat.div_div_eq_div_mul, Nat.pow_div hj.le (by decide), decide_eq_true_eq]
    obtain ⟨q, hq⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 hdiv
    have h₁ : 4 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    have h₂ : 2 ∣ 2^(M-j) := dvd_pow_self 2 (by omega)
    have h₃ := Nat.two_pow_pos (M-j)
    have ho : Odd ((2^d - 1) * q) := Nat.odd_iff.mpr (by omega)
    rw [show 2^(M-j) = 1 + (2^d - 1) * q by omega, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (by omega), zero_add]
    exact Nat.odd_iff.mp (Nat.odd_mul.mp ho).2
  let union (f : ℕ → ℕ) (l : List ℕ) := l.foldr (fun x a => f x ||| a) 0
  have mem (f : ℕ → ℕ) (l : List ℕ) (j : ℕ) :
      (union f l).testBit j = true ↔ ∃ x ∈ l, (f x).testBit j = true := by
    induction l with
    | nil => simp [union]
    | cons x xs ih =>
      simp [union, Nat.testBit_or] at ih ⊢
      rw [ih]
  let N : ℕ := 10^7
  let ps := (List.range 3163).filter (fun p => p.minFac == p && decide (2 ≤ p))
  let bad := union (fun p => 2^N / (2^(p*p) - 1)) ps
  let good := (2^N - 1) &&& ((2^N - 1) ^^^ bad)
  -- Shift the squarefree mask by each power of two and check coverage of odd n ≥ 3.
  let hits := union (fun i => good >>> (2^i)) (List.range 24)
  have cert : 2^(N-1) / 3 &&& hits = 2^(N-1) / 3 := by decide +kernel
  have hbit : (2^(N-1) / 3).testBit (N-n) = true :=
    mark (d := 2) (by omega) le_rfl (by
      rw [Nat.odd_iff] at hn
      omega)
  have hh := congrArg (fun a : ℕ => a.testBit (N-n)) cert
  simp only [Nat.testBit_and, hbit, Bool.true_and] at hh
  obtain ⟨i, _, hi⟩ := (mem _ _ _).mp hh
  simp only [Nat.testBit_shiftRight, good, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨hlt, hb⟩ := hi
  refine ⟨n - 2^i, i, Nat.squarefree_iff_prime_squarefree.mpr ?_, by omega⟩
  intro p hp hd
  have hle := Nat.le_of_dvd (by omega) hd
  have hpp := hle.trans_lt ((Nat.sub_le _ _).trans_lt h)
  have hsq : p * p < 3163 * 3163 := hpp.trans (by decide)
  have hp' : p ∈ ps := List.mem_filter.mpr ⟨List.mem_range.mpr
    (lt_of_not_ge fun h₀ => hsq.not_ge (Nat.mul_le_mul h₀ h₀)), by simp [hp.minFac_eq, hp.two_le]⟩
  have he : N - (2^i + (N-n)) = n - 2^i := by omega
  have hm : bad.testBit (2^i + (N-n)) = true :=
    (mem _ _ _).mpr ⟨p, hp', mark hlt (by nlinarith [hp.two_le]) (by rwa [he])⟩
  simp [hm, hlt] at hb

/--
Every odd $1 < n < 2^50$ is the sum of a squarefree number and a power of 2.
-/
@[category research solved, AMS 11]
theorem erdos_11.variants.finite_bound2 (n : ℕ) (hn : Odd n) (h : n < 2^50) (hn' : 1 < n) :
    ∃ k l : ℕ , Squarefree k ∧ n = k + 2^l := by
  sorry

/--
Suppose that every odd $n > 1$ is the sum of a squarefree number and a power of 2. Then the set of
primes $p$ such that $2^p \not\equiv 2 \pmod{p^2}$ (the non-Wieferich primes) is infinite.
This follows from Theorem 1 in [GrSo98].
[GrSo98] Granville, A. and Soundararajan, K., A Binary Additive Problem of Erdős and the Order of $2$ mod $p^2$. The Ramanujan Journal (1998), 283-298.
-/
@[category research solved, AMS 11]
theorem erdos_11.variants.granville_soundararajan (H : type_of% erdos_11.variants.all_odd) :
    {p : ℕ | p.Prime ∧ ¬ 2 ^ p ≡ 2 [MOD p ^ 2]}.Infinite := by
  sorry

end Erdos11
