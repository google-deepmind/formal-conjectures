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
# Erdős Problem 1052

*References:*
- [erdosproblems.com/1052](https://www.erdosproblems.com/1052)
- [SuWa66] Subbarao, M. V. and Warren, L. J., *Unitary perfect numbers*.
  Canad. Math. Bull. 9 (1966), 147–153.
- [SCNW72] Subbarao, M. V., Cook, T. J., Newberry, R. S. and Weber, J. M.,
  *On unitary perfect numbers*. Delta 3 (1972), no. 1, 22–26.
- [Wa87] Wall, C. R., *On the largest odd component of a unitary perfect number*.
  Fibonacci Quart. 25 (1987), 312–316.
-/

@[expose] public section

namespace Erdos1052

/-- A proper unitary divisor of $n$ is a divisor $d$ of $n$
such that $d$ is coprime to $n/d$, and $d < n$. -/
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

/-- A number $n > 0$ is a unitary perfect number if it is the sum of its proper unitary divisors. -/
def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n

/--
Are there only finitely many unitary perfect numbers? -/
@[category research open, question, AMS 11]
theorem erdos_1052 :
    {n | IsUnitaryPerfect n}.Finite := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
All unitary perfect numbers are even.

Formal proof linked here provided by AlphaProof.
-/
@[category research solved, AMS 11, formal_proof using formal_conjectures at "https://github.com/mzhorvath1/formal-conjectures/blob/b70a2ddf5e55f743aac9d4f4a907786b39bc9807/FormalConjectures/ErdosProblems/1052.lean#L46"]
theorem even_of_isUnitaryPerfect (n : ℕ) (hn : IsUnitaryPerfect n) : Even n := by
  sorry

/--
Subbarao and Warren [SuWa66] classified all unitary perfect numbers $n$ with $2$-adic valuation
$v_2(n) \le 2$, proving that $6$, $60$, and $90$ are the only such unitary perfect numbers.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000058&version=1"]
theorem erdos_1052.variants.subbarao_warren (n : ℕ) :
    (IsUnitaryPerfect n ∧ n.factorization 2 ≤ 2) ↔ n ∈ ({6, 60, 90} : Set ℕ) := by
  sorry

/--
Subbarao, Cook, Newberry and Weber [SCNW72] showed that every unitary perfect number $2^a m$ with
$m$ odd, other than $6$, $60$, $90$ and $87360$, has $a \ge 11$ (as reported by Wall [Wa87]).
In particular, $6$, $60$, $90$ and $87360 = 2^6 \cdot 3 \cdot 5 \cdot 7 \cdot 13$ are the only
unitary perfect numbers $n$ with $v_2(n) \le 6$. This extends the case $v_2(n) \le 2$ of
Subbarao and Warren [SuWa66] above.
-/
@[category research solved, AMS 11]
theorem erdos_1052.variants.v2_le_six (n : ℕ) :
    (IsUnitaryPerfect n ∧ n.factorization 2 ≤ 6) ↔ n ∈ ({6, 60, 90, 87360} : Set ℕ) := by
  sorry

@[category test, AMS 11]
theorem isUnitaryPerfect_6 : IsUnitaryPerfect 6 := by
  norm_num [IsUnitaryPerfect, properUnitaryDivisors]
  decide +kernel

@[category test, AMS 11]
theorem isUnitaryPerfect_60 : IsUnitaryPerfect 60 := by
  norm_num [IsUnitaryPerfect, properUnitaryDivisors]
  decide +kernel

@[category test, AMS 11]
theorem isUnitaryPerfect_90 : IsUnitaryPerfect 90 := by
  norm_num [IsUnitaryPerfect, properUnitaryDivisors]
  decide +kernel

open scoped Pointwise in
/-- Writing the divisors of $87360 = 2^6 \cdot 3 \cdot 5 \cdot 7 \cdot 13$ as a pointwise
product keeps the kernel computation small. -/
@[category test, AMS 11]
theorem isUnitaryPerfect_87360 : IsUnitaryPerfect 87360 := by
  have h : properUnitaryDivisors 87360 =
      {d ∈ Nat.divisors 64 * Nat.divisors 3 * Nat.divisors 5 * Nat.divisors 7 * Nat.divisors 13 |
        d < 87360 ∧ d.Coprime (87360 / d)} := by
    simp only [← Nat.divisors_mul]
    ext d; simp only [properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors]
    exact ⟨fun ⟨⟨_, h⟩, hd, hc⟩ ↦ ⟨⟨hd, by norm_num⟩, h, hc⟩,
      fun ⟨⟨hd, _⟩, h, hc⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd (by norm_num), h⟩, hd, hc⟩⟩
  rw [IsUnitaryPerfect, h]
  decide +kernel

@[category test, AMS 11, formal_proof using formal_conjectures at "https://github.com/Sanexxxx777/formal-conjectures/blob/be8aed15e8888a08bbe723170698e26c046412a4/FormalConjectures/ErdosProblems/1052.lean#L346"]
theorem isUnitaryPerfect_146361946186458562560000 : IsUnitaryPerfect 146361946186458562560000 := by
  sorry

end Erdos1052
