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
# Least $m > 1$ such that $k! \not\equiv n! \pmod{m}$ for all $0 < k < n$

For each integer $n \ge 1$, $a(n)$ is the least integer $m > 1$ such that
$k! \not\equiv n! \pmod{m}$ for every integer $k$ with $0 < k < n$.

*References:*
- [A210642](https://oeis.org/A210642)
-/

@[expose] public section

namespace OeisA210642

open Finset

/-- There is an integer $m > 1$ such that $k! \not\equiv n! \pmod{m}$ for every $0 < k < n$. -/
@[category API, AMS 11]
theorem exists_modulus (n : ℕ) :
    ∃ m, 1 < m ∧ ∀ k ∈ Ioo 0 n, ¬ n.factorial ≡ k.factorial [MOD m] := by
  refine ⟨n.factorial + 1, Nat.succ_lt_succ (Nat.factorial_pos n), ?_⟩
  intro k hk
  obtain ⟨hk0, hkn⟩ := mem_Ioo.mp hk
  have hlt : k.factorial < n.factorial := Nat.factorial_lt_of_lt hk0 hkn
  rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.lt_succ_self _),
    Nat.mod_eq_of_lt (hlt.trans (Nat.lt_succ_self _))]
  exact hlt.ne.symm

/-- Least integer $m > 1$ such that $k! \not\equiv n! \pmod{m}$ for every $0 < k < n$. -/
def a (n : ℕ) : ℕ :=
  Nat.find (exists_modulus n)

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by
  rw [a, Nat.find_eq_iff]
  decide

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by
  rw [a, Nat.find_eq_iff]
  decide

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by
  rw [a, Nat.find_eq_iff]
  decide

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 4 := by
  rw [a, Nat.find_eq_iff]
  decide

/-- Value of the sequence `a` at 5. -/
@[category test, AMS 11]
theorem a_5 : a 5 = 5 := by
  rw [a, Nat.find_eq_iff]
  decide

/-- Value of the sequence `a` at 6. -/
@[category test, AMS 11]
theorem a_6 : a 6 = 9 := by
  rw [a, Nat.find_eq_iff]
  decide

/--
Conjecture: $a(n)$ is a prime not exceeding $2n$ with the only exceptions $a(4) = 4$ and
$a(6) = 9$.

The sequence on OEIS is indexed from $n = 1$. The case $n = 0$ makes the condition on $k$
vacuous, so this bound is stated only for positive $n$.
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 0 < n) (h4 : n ≠ 4) (h6 : n ≠ 6) :
    (a n).Prime ∧ a n ≤ 2 * n := by
  sorry

/-- `n!` modulo `m`, multiplying in `1, …, n` and reducing modulo `m` at each step. -/
private def factorialMod : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | n + 1, m => factorialMod n m * (n + 1) % m

@[category API, AMS 11]
private theorem factorialMod_eq (n m : ℕ) : factorialMod n m = n.factorial % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factorialMod, Nat.factorial_succ, ih, Nat.mul_mod (n.factorial % m) (n + 1),
      Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

/--
`m > 1` and `k! ≢ n! (mod m)` for every `0 < k < n`, computed with `factorialMod`.
-/
private def separatesFactorials (n m : ℕ) : Bool :=
  decide (1 < m) &&
    (List.range' 1 (n - 1)).all fun k => decide (factorialMod n m ≠ factorialMod k m)

@[category API, AMS 11]
private theorem mem_Ioo_iff_range' (n k : ℕ) :
    k ∈ Ioo 0 n ↔ k ∈ List.range' 1 (n - 1) := by
  rw [mem_Ioo, List.mem_range'_1]
  omega

@[category API, AMS 11]
private theorem separatesFactorials_iff (n m : ℕ) :
    separatesFactorials n m = true ↔
      1 < m ∧ ∀ k ∈ Ioo 0 n, ¬n.factorial ≡ k.factorial [MOD m] := by
  unfold separatesFactorials
  simp only [Bool.and_eq_true_iff, decide_eq_true_iff, List.all_eq_true, Nat.ModEq,
    factorialMod_eq]
  constructor
  · rintro ⟨hm, hk⟩
    exact ⟨hm, fun k hkI => hk k ((mem_Ioo_iff_range' n k).mp hkI)⟩
  · rintro ⟨hm, hk⟩
    exact ⟨hm, fun k hkL => hk k ((mem_Ioo_iff_range' n k).mpr hkL)⟩

/-- Every $m$ with $1 < m < n$ fails to separate the factorials, since $m! \equiv n! \equiv 0 \pmod{m}$. -/
@[category API, AMS 11]
private theorem not_separates_of_lt {n m : ℕ} (hm : 1 < m) (hmn : m < n) :
    ¬(1 < m ∧ ∀ k ∈ Ioo 0 n, ¬n.factorial ≡ k.factorial [MOD m]) := by
  rintro ⟨-, hk⟩
  have hm0 : 0 < m := by omega
  have hmod : n.factorial ≡ m.factorial [MOD m] := by
    rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hm0 (Nat.le_of_lt hmn)),
      Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hm0 le_rfl)]
  exact hk m (mem_Ioo.mpr ⟨hm0, hmn⟩) hmod

/-- First modulus that can separate the factorials: `n` for `n ≥ 2`, and `2` for `n = 1`. -/
private def searchFrom (n : ℕ) : ℕ := max n 2

/-- Candidate moduli from `searchFrom n` through `2 * n`. -/
private def modulusCandidates (n : ℕ) : List ℕ :=
  List.range' (searchFrom n) (2 * n + 1 - searchFrom n)

/-- Least candidate modulus that separates the factorials, or `0` if none does. -/
private def aFast (n : ℕ) : ℕ :=
  (modulusCandidates n).find? (separatesFactorials n) |>.getD 0

@[category API, AMS 11]
private theorem aFast_eq_some {n : ℕ} (h : separatesFactorials n (aFast n) = true) :
    (List.range' (searchFrom n) (2 * n + 1 - searchFrom n)).find? (separatesFactorials n) =
      some (aFast n) := by
  unfold aFast modulusCandidates at h ⊢
  cases hfind : (List.range' (searchFrom n) (2 * n + 1 - searchFrom n)).find?
      (separatesFactorials n) with
  | none =>
    simp only [hfind, Option.getD_none] at h
    simp [separatesFactorials] at h
  | some m =>
    simp only [Option.getD_some]

@[category API, AMS 11]
private theorem a_eq_aFast {n : ℕ} (h : separatesFactorials n (aFast n) = true) :
    a n = aFast n := by
  have hfind := aFast_eq_some h
  rw [List.find?_range'_eq_some] at hfind
  obtain ⟨-, -, hsmall⟩ := hfind
  rw [a, Nat.find_eq_iff]
  refine ⟨(separatesFactorials_iff n (aFast n)).1 h, ?_⟩
  intro k hk hkP
  have hsep : separatesFactorials n k = true := (separatesFactorials_iff n k).2 hkP
  by_cases hkn : k < n
  · exact not_separates_of_lt hkP.1 hkn hkP
  · have hfrom : searchFrom n ≤ k := by
      unfold searchFrom
      omega
    exact (Bool.not_eq.mp (hsmall k hfrom hk)) hsep

/--
For each `n ∈ [1, N]` other than `4` and `6`, `aFast n` separates the factorials, is prime, and is
at most `2 * n`.
-/
private def conjectureCert (N : ℕ) : Bool :=
  (List.range' 1 N).all fun n =>
    n == 4 || n == 6 ||
      separatesFactorials n (aFast n) && decide ((aFast n).Prime) &&
        decide (aFast n ≤ 2 * n)

@[category API, AMS 11]
private theorem conjecture_of_cert {N n : ℕ} (hcert : conjectureCert N = true) (hn : 0 < n)
    (hN : n ≤ N) (h4 : n ≠ 4) (h6 : n ≠ 6) : (a n).Prime ∧ a n ≤ 2 * n := by
  have hmem : n ∈ List.range' 1 N := by
    rw [List.mem_range'_1]
    omega
  have htrue := (List.all_eq_true.mp hcert) n hmem
  have h4f : (n == 4) = false :=
    Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq_true_eq] using h4)
  have h6f : (n == 6) = false :=
    Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq_true_eq] using h6)
  rw [h4f, h6f] at htrue
  obtain ⟨hsepPrime, hle⟩ := Bool.and_eq_true_iff.mp htrue
  obtain ⟨hsep, hprime⟩ := Bool.and_eq_true_iff.mp hsepPrime
  have heq : a n = aFast n := a_eq_aFast hsep
  rw [heq]
  exact ⟨decide_eq_true_iff.mp hprime, decide_eq_true_iff.mp hle⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 10000 in
/--
The conjecture holds for every positive integer $n \le 100$, except the known exceptions
$n = 4$ and $n = 6$.
-/
@[category research solved, AMS 11]
theorem conjecture.variants.le_100 (n : ℕ) (hn : 0 < n) (hN : n ≤ 100) (h4 : n ≠ 4)
    (h6 : n ≠ 6) : (a n).Prime ∧ a n ≤ 2 * n :=
  conjecture_of_cert (by decide) hn hN h4 h6

end OeisA210642
