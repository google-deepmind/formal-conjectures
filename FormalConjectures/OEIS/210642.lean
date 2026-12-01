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

end OeisA210642
