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
import FormalConjectures.Wikipedia.WieferichPrime
import FormalConjectures.Wikipedia.WieferichMirimanoffPrime

/-! Restrictions on common primes and the distinction between finiteness and exhaustion. -/

namespace Batch121

open WieferichMirimanoffPrime

theorem smooth_base {p : ℕ} (h : IsWieferichPrime p) (g : IsMirimanoffPrime p)
    (i j : ℕ) : IsWieferichPrimeBase (2^i * 3^j) p := by
  apply IsWieferichPrimeBase.of_pow_modEq h.prime
  rw [mul_pow, pow_right_comm (2 : ℕ) i (p-1), pow_right_comm (3 : ℕ) j (p-1)]
  have a := (h.pow_modEq (by decide)).pow i
  have b := (g.pow_modEq (by decide)).pow j
  simpa only [one_pow, one_mul] using a.mul b

set_option maxRecDepth 8192 in
theorem common_outside {p : ℕ} (h : IsWieferichPrime p) (g : IsMirimanoffPrime p) :
    ¬ (p = 11 ∨ p = 1006003) ∧ ¬ (p = 1093 ∨ p = 3511) := by
  constructor
  · rintro (rfl | rfl)
    · exact isMirimanoffPrime_and_not_isWieferichPrime_11.2 h
    · exact isMirimanoffPrime_and_not_isWieferichPrime_1006003.2 h
  · rintro (rfl | rfl)
    · exact absurd g.sq_dvd_pow_sub_one (by decide +kernel)
    · exact absurd g.sq_dvd_pow_sub_one (by decide +kernel)

theorem infinite_refutes_list (h : {p : ℕ | IsWieferichPrime p}.Infinite) :
    ¬ (∀ p, IsWieferichPrime p ↔ p = 1093 ∨ p = 3511) := by
  intro hl
  apply h
  apply ((Set.finite_singleton (1093 : ℕ)).union (Set.finite_singleton 3511)).subset
  intro p hp
  exact (hl p).mp hp

#print axioms smooth_base
#print axioms common_outside
#print axioms infinite_refutes_list
end Batch121
