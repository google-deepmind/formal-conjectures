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
# Ore's Conjecture on Harmonic Divisor Numbers

A positive integer $n$ is a *harmonic divisor number* (or *Ore number*) if the harmonic mean of
its positive divisors is an integer. Since the harmonic mean of the divisors of $n$ equals
$n \cdot \tau(n) / \sigma(n)$, where $\tau(n)$ is the number of divisors and $\sigma(n)$ their sum,
this is equivalent to $\sigma(n) \mid n \cdot \tau(n)$.

Ore showed that every perfect number is a harmonic divisor number, and conjectured that $1$ is the
only odd harmonic divisor number. The conjecture implies that no odd perfect numbers exist.

*References:*
- [Wikipedia: Harmonic divisor number](https://en.wikipedia.org/wiki/Harmonic_divisor_number)
- [MathWorld: Ore's Conjecture](https://mathworld.wolfram.com/OresConjecture.html)
- [OEIS A001599](https://oeis.org/A001599)
-/

@[expose] public section

namespace OresConjecture

open scoped ArithmeticFunction.sigma

/--
A positive integer $n$ is a *harmonic divisor number* if the harmonic mean of its divisors is an
integer, i.e. if $\sigma(n) \mid n \cdot \tau(n)$.
-/
def IsHarmonicDivisorNumber (n : ℕ) : Prop :=
  σ 1 n ∣ n * n.divisors.card

instance (n : ℕ) : Decidable (IsHarmonicDivisorNumber n) :=
  inferInstanceAs (Decidable (_ ∣ _))

/--
**Ore's conjecture.** The only odd harmonic divisor number is $1$.
-/
@[category research open, AMS 11]
theorem ores_conjecture (n : ℕ) (hodd : Odd n) (h : IsHarmonicDivisorNumber n) : n = 1 := by
  sorry

/-- $1$ is a harmonic divisor number. -/
@[category test, AMS 11]
theorem isHarmonicDivisorNumber_one : IsHarmonicDivisorNumber 1 := by
  decide

/-- The perfect number $6$ is a harmonic divisor number. -/
@[category test, AMS 11]
theorem isHarmonicDivisorNumber_six : IsHarmonicDivisorNumber 6 := by
  decide

/-- $140$ is a harmonic divisor number that is not perfect. -/
@[category test, AMS 11]
theorem isHarmonicDivisorNumber_140 : IsHarmonicDivisorNumber 140 := by
  decide

/-- The odd number $9$ is not a harmonic divisor number. -/
@[category test, AMS 11]
theorem not_isHarmonicDivisorNumber_nine : ¬ IsHarmonicDivisorNumber 9 := by
  decide

end OresConjecture
