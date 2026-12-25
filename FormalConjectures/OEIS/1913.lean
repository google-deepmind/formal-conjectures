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
# Full reptend primes

A prime $p$ not dividing $10$ is a *full reptend prime* if the decimal expansion of $1/p$ has
period $p - 1$, the longest possible period. Equivalently, $10$ is a primitive root modulo $p$.
OEIS A001913 lists these primes, beginning with $7, 17, 19, 23, 29, 47, \dots$. Artin's
conjecture on primitive roots predicts that they have positive density among the primes, but it
is not known unconditionally that there are infinitely many full reptend primes.

*References:*
- [A001913](https://oeis.org/A001913)
- [Wikipedia](https://en.wikipedia.org/wiki/Full_reptend_prime)
-/

@[expose] public section

namespace OeisA1913

/--
A prime $p$ is a full reptend prime in base $10$ if $p$ does not divide $10$ and no positive
proper divisor $d$ of $p - 1$ satisfies $10^d \equiv 1 \pmod p$.
-/
def IsFullReptendPrime (p : ℕ) : Prop :=
  p.Prime ∧ ¬ p ∣ 10 ∧
    ∀ d : ℕ, 0 < d → d ∣ p - 1 → 10 ^ d ≡ 1 [MOD p] → d = p - 1

@[category test, AMS 11]
theorem seven_is_full_reptend : IsFullReptendPrime 7 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro d hd hdiv hmod
  have hdle : d ≤ 6 := Nat.le_of_dvd (by norm_num) hdiv
  interval_cases d <;> simp_all [Nat.ModEq]

@[category test, AMS 11]
theorem seventeen_is_full_reptend : IsFullReptendPrime 17 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro d hd hdiv hmod
  have hdle : d ≤ 16 := Nat.le_of_dvd (by norm_num) hdiv
  interval_cases d <;> simp_all [Nat.ModEq]

@[category test, AMS 11]
theorem eleven_not_full_reptend : ¬ IsFullReptendPrime 11 := by
  intro h
  have hmod : 10 ^ 2 ≡ 1 [MOD 11] := by norm_num [Nat.ModEq]
  have := h.2.2 2 (by norm_num) (by norm_num) hmod
  norm_num at this

/--
Conjecture: there are infinitely many full reptend primes in base $10$.
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {p : ℕ | IsFullReptendPrime p} := by
  sorry

end OeisA1913
