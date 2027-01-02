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
# OEIS A064591

A number $n$ is a nonunitary perfect number if the sum of its nonunitary
divisors equals $n$. A divisor $d$ of $n$ is nonunitary if $\gcd(d, n/d) > 1$.
It is conjectured that the only such numbers are of the form $4P$, where $P$ is
an even perfect number.

*References:*
- [OEIS A064591](https://oeis.org/A064591)
-/

@[expose] public section


namespace OeisA064591

/-- Predicate for a divisor being nonunitary. -/
def isNonunitaryDivisor (n d : Nat) : Prop :=
  d ∣ n ∧ Nat.gcd d (n / d) > 1

/-- Nonunitary divisibility is decidable. -/
instance (n d : Nat) : Decidable (isNonunitaryDivisor n d) :=
  inferInstanceAs (Decidable (d ∣ n ∧ Nat.gcd d (n / d) > 1))

/-- The sum of nonunitary divisors of $n$. -/
def sumNonunitaryDivisors (n : Nat) : Nat :=
  ∑ d ∈ (Nat.divisors n).filter (isNonunitaryDivisor n), d

/--
A number $n$ is a nonunitary perfect number if the sum of its nonunitary
divisors equals $n$.
-/
def isNonunitaryPerfect (n : Nat) : Prop :=
  0 < n ∧ sumNonunitaryDivisors n = n

/--
Conjecture: Every nonunitary perfect number $n$ is of the form $4P$,
where $P$ is an even perfect number.
-/
@[category research open, AMS 11]
theorem nonunitary_perfect_eq_four_mul_even_perfect :
    ∀ n : Nat, isNonunitaryPerfect n →
      ∃ P : Nat, Even P ∧ ArithmeticFunction.sigma 1 P = 2 * P ∧ n = 4 * P := by
  sorry

end OeisA064591
