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

public import FormalConjecturesForMathlib.NumberTheory.Bala79727.BinomModP3
public import FormalConjecturesForMathlib.NumberTheory.Bala79727.ClausenWronskian
public import FormalConjecturesForMathlib.NumberTheory.Bala79727.InertSupercong

@[expose] public section

/-!
# Proofs of Peter Bala's Conjectures 1 and 2 on OEIS A079727

For $a(n) = \sum_{k=0}^n \binom{2k}{k}^3$ and every prime $p \equiv 3, 5, 6 \pmod 7$ (OEIS A003625):
1. `Bala79727.conjecture2`: $a(p(p - 1)) \equiv p^2 \pmod{p^3}$.
2. `Bala79727.conjecture1`: $a(p^2) \equiv 8 + p^2 \pmod{p^3}$.
-/

namespace Bala79727

/--
Conjecture 2 (Peter Bala, 2024):
If prime $p \equiv 3, 5, 6 \pmod 7$ then $a(p(p-1)) \equiv p^2 \pmod{p^3}$.
-/
theorem conjecture2 (p : ℕ) (hprime : p.Prime)
    (hp7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    balaA (p * (p - 1)) ≡ p ^ 2 [MOD p ^ 3] := by
  by_cases hp3 : p = 3
  · subst hp3
    decide
  · have hp2 : p ≠ 2 := by intro h; subst h; omega
    have hp4 : p ≠ 4 := by intro h; subst h; exact absurd hprime (by decide)
    have hp5 : 5 ≤ p := by have := hprime.two_le; omega
    have hp7ne : p ≠ 7 := by omega
    have : Fact p.Prime := ⟨hprime⟩
    have hS0 : p ^ 2 ∣ halfS0 p :=
      p_sq_dvd_halfS0_of_inert hprime hp5 hp7
    have hS0_p : (halfS0 p : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hS0)
    have hleg : (-7 : ZMod p) ^ ((p - 1) / 2) = -1 :=
      neg7_pow_half_eq_neg_one hprime hp5 hp7
    have ⟨hS1, hT1, hS2Cr⟩ :=
      wronskian_identities_of_inert hp5 hp7ne hleg hS0_p
    exact balaA_p_mul_pred_mod_p3 hprime hp5 hS0 hS1 hT1 hS2Cr

/--
Conjecture 1 (Peter Bala, 2024):
If prime $p \equiv 3, 5, 6 \pmod 7$ then $a(p^2) \equiv 8 + p^2 \pmod{p^3}$.
-/
theorem conjecture1 (p : ℕ) (hprime : p.Prime)
    (hp7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    balaA (p ^ 2) ≡ 8 + p ^ 2 [MOD p ^ 3] := by
  have h2 := conjecture2 p hprime hp7
  by_cases hp3 : p = 3
  · subst hp3
    decide
  · have hp2 : p ≠ 2 := by intro h; subst h; omega
    have hp4 : p ≠ 4 := by intro h; subst h; exact absurd hprime (by decide)
    have hp5 : 5 ≤ p := by have := hprime.two_le; omega
    exact balaA_p_sq_mod_p3_of_pred hprime hp5 h2

end Bala79727
