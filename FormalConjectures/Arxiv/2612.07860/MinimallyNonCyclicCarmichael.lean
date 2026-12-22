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
public import FormalConjectures.Wikipedia.AgohGiuga

/-!
# Minimally non-cyclic Carmichael numbers

Let $n = p_1 p_2 \cdots p_k$ ($k \ge 3$) be a Carmichael number, and write $p_i - 1 = 2 d_i$.
The number $n$ is *minimally non-cyclic* if the $d_i$ are pairwise coprime, equivalently if
$\gcd(p - 1, q - 1) = 2$ for any two distinct prime factors $p, q$ of $n$.

Conjecture 6.1 of the paper below asserts that the only minimally non-cyclic Carmichael numbers
are $561 = 3 \cdot 11 \cdot 17$ and $6601 = 7 \cdot 23 \cdot 41$. The paper proves this for
$k \le 6$; the statement for arbitrary $k$ remains open.

*Reference:* [aiXiv:2612.07860v3](https://aixiv.online/abs/2612.07860)
**Minimally Non-Cyclic Carmichael Numbers: Complete Classification for $k \le 6$, Parity Locks,
Polynomial Family No-Go, and Pure-Kernel Lean 4 Verification**
by *MingKai Su*
-/

@[expose] public section

namespace Arxiv.«2612.07860»

/--
A Carmichael number $n$ is *minimally non-cyclic* if $\gcd(p - 1, q - 1) = 2$ for any two
distinct prime factors $p, q$ of $n$. For odd prime factors this says that the halved totients
$d_i = (p_i - 1) / 2$ are pairwise coprime.
-/
def IsMinimallyNonCyclicCarmichael (n : ℕ) : Prop :=
  IsCarmichael n ∧
    ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → Nat.gcd (p - 1) (q - 1) = 2

/--
**Conjecture 6.1.** The only minimally non-cyclic Carmichael numbers are $561$ and $6601$.
-/
@[category research open, AMS 11]
theorem minimallyNonCyclicCarmichael_iff (n : ℕ) :
    IsMinimallyNonCyclicCarmichael n ↔ n = 561 ∨ n = 6601 := by
  sorry

/-- Set form of `minimallyNonCyclicCarmichael_iff`: the set of minimally non-cyclic Carmichael
numbers is $\{561, 6601\}$. -/
@[category research open, AMS 11]
theorem minimallyNonCyclicCarmichael_set :
    {n : ℕ | IsMinimallyNonCyclicCarmichael n} = {561, 6601} := by
  sorry

/-- Korselt's criterion for a concrete composite $n$, with the prime divisors of $n$ read off
from its prime factorization. -/
@[category API, AMS 11]
theorem isCarmichael_of_primeFactorsList {n : ℕ} (hn : n.Composite)
    (hsq : n.primeFactorsList.Nodup)
    (hdvd : ∀ p ∈ n.primeFactorsList, (p - 1 : ℕ) ∣ (n - 1 : ℕ)) : IsCarmichael n := by
  refine (AgohGiuga.korselts_criterion n hn).mpr
    ⟨(Nat.squarefree_iff_nodup_primeFactorsList (by have := hn.1; omega)).mpr hsq, fun p hp hpn => ?_⟩
  exact hdvd p ((Nat.mem_primeFactorsList (by have := hn.1; omega)).mpr ⟨hp, hpn⟩)

/-- $561 = 3 \cdot 11 \cdot 17$ is a minimally non-cyclic Carmichael number. -/
@[category test, AMS 11]
theorem isMinimallyNonCyclicCarmichael_561 : IsMinimallyNonCyclicCarmichael 561 := by
  have hl : Nat.primeFactorsList 561 = [3, 11, 17] := by decide +kernel
  refine ⟨isCarmichael_of_primeFactorsList (by norm_num [Nat.Composite]) (by rw [hl]; decide)
    (by rw [hl]; decide), ?_⟩
  rw [← Nat.toFinset_factors, hl]
  decide

/-- $6601 = 7 \cdot 23 \cdot 41$ is a minimally non-cyclic Carmichael number. -/
@[category test, AMS 11]
theorem isMinimallyNonCyclicCarmichael_6601 : IsMinimallyNonCyclicCarmichael 6601 := by
  have hl : Nat.primeFactorsList 6601 = [7, 23, 41] := by decide +kernel
  refine ⟨isCarmichael_of_primeFactorsList (by norm_num [Nat.Composite]) (by rw [hl]; decide)
    (by rw [hl]; decide), ?_⟩
  rw [← Nat.toFinset_factors, hl]
  decide

/-- $1105 = 5 \cdot 13 \cdot 17$ is a Carmichael number, but not minimally non-cyclic, since
$\gcd(5 - 1, 13 - 1) = 4$. -/
@[category test, AMS 11]
theorem not_isMinimallyNonCyclicCarmichael_1105 :
    IsCarmichael 1105 ∧ ¬ IsMinimallyNonCyclicCarmichael 1105 := by
  have hl : Nat.primeFactorsList 1105 = [5, 13, 17] := by decide +kernel
  refine ⟨isCarmichael_of_primeFactorsList (by norm_num [Nat.Composite]) (by rw [hl]; decide)
    (by rw [hl]; decide), fun h => ?_⟩
  have h5 : 5 ∈ (1105 : ℕ).primeFactors := by rw [← Nat.toFinset_factors, hl]; decide
  have h13 : 13 ∈ (1105 : ℕ).primeFactors := by rw [← Nat.toFinset_factors, hl]; decide
  have := h.2 5 h5 13 h13 (by norm_num)
  norm_num at this

/-- $1729 = 7 \cdot 13 \cdot 19$ is a Carmichael number, but not minimally non-cyclic, since
$\gcd(7 - 1, 13 - 1) = 6$. -/
@[category test, AMS 11]
theorem not_isMinimallyNonCyclicCarmichael_1729 :
    IsCarmichael 1729 ∧ ¬ IsMinimallyNonCyclicCarmichael 1729 := by
  have hl : Nat.primeFactorsList 1729 = [7, 13, 19] := by decide +kernel
  refine ⟨isCarmichael_of_primeFactorsList (by norm_num [Nat.Composite]) (by rw [hl]; decide)
    (by rw [hl]; decide), fun h => ?_⟩
  have h7 : 7 ∈ (1729 : ℕ).primeFactors := by rw [← Nat.toFinset_factors, hl]; decide
  have h13 : 13 ∈ (1729 : ℕ).primeFactors := by rw [← Nat.toFinset_factors, hl]; decide
  have := h.2 7 h7 13 h13 (by norm_num)
  norm_num at this

end Arxiv.«2612.07860»
