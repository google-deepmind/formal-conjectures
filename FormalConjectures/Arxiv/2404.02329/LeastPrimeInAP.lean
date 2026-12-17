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
# Wagstaff's conjecture on the least prime in an arithmetic progression, refined

For coprime `a` and `n`, let `P(n, a)` be the least prime congruent to `a` modulo `n`, and let
`P(n)` be the maximum of `P(n, a)` over the residues `a` coprime to `n`. Wagstaff conjectured in
1979 that `P(n) ∼ φ(n) log n log φ(n)` for most `n`. Fiori refines this with numerical evidence up
to `10^8`. The conjectures below are Conjecture 9 (explicit constants `3` and `0.5`) and the
`limsup` and `liminf` statements from Conjectures 5 and 8.

*Reference:* [The Least Prime in Arithmetic an Progression](https://arxiv.org/abs/2404.02329)

**The Least Prime in Arithmetic an Progression**
by *Andrew Fiori*
-/

@[expose] public section

open Nat

namespace Arxiv.«2404.02329»

/-- `leastPrimeIn n a` is `P(n, a)`, the least prime congruent to `a` modulo `n`. -/
noncomputable def leastPrimeIn (n a : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ p ≡ a [MOD n]}

/-- `maxLeastPrime n` is `P(n)`, the largest of the least primes `P(n, a)` over the residues `a`
coprime to `n`. -/
noncomputable def maxLeastPrime (n : ℕ) : ℕ :=
  ((Finset.range n).filter (Nat.Coprime n)).sup (leastPrimeIn n)

/-- The normalized quantity `P(n) / (φ(n) log n log φ(n))`. -/
noncomputable def wagstaffRatio (n : ℕ) : ℝ :=
  (maxLeastPrime n : ℝ) / (n.totient * Real.log n * Real.log n.totient)

/-- **Fiori's conjecture (upper bound)**: for all `n > 3`,
`P(n) < 3 φ(n) log n log φ(n)`. -/
@[category research open, AMS 11]
theorem least_prime_upper (n : ℕ) (hn : 3 < n) :
    (maxLeastPrime n : ℝ) < 3 * n.totient * Real.log n * Real.log n.totient := by
  sorry

/-- **Fiori's conjecture (lower bound)**: for all `n > 570`,
`P(n) > 0.5 φ(n) log n log φ(n)`. -/
@[category research open, AMS 11]
theorem least_prime_lower (n : ℕ) (hn : 570 < n) :
    (1 / 2 : ℝ) * n.totient * Real.log n * Real.log n.totient < maxLeastPrime n := by
  sorry

/-- **Fiori's conjecture (limsup)**: the ratio `P(n) / (φ(n) log n log φ(n))` has `limsup`
equal to `2`. -/
@[category research open, AMS 11]
theorem wagstaffRatio_limsup :
    Filter.limsup wagstaffRatio Filter.atTop = 2 := by
  sorry

/-- **Fiori's conjecture (liminf)**: the ratio `P(n) / (φ(n) log n log φ(n))` has `liminf`
equal to `1`. -/
@[category research open, AMS 11]
theorem wagstaffRatio_liminf :
    Filter.liminf wagstaffRatio Filter.atTop = 1 := by
  sorry

end Arxiv.«2404.02329»
