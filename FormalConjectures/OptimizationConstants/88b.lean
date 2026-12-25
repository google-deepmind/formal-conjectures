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
# Tao's Optimization Constant 88b / exponent for bounded gaps between many primes

Writing `p_n` for the `n`-th prime and
`H_m = liminf_n (p_{n+m} - p_n)`, the constant is
`C88b = limsup_m log H_m / m`,
the least `c` such that `H_m ≪ exp((c + ε) m)` for every `ε > 0`.

Maynard proved that every `H_m` is finite; the best known upper bound is `3.8075`.
Conjecturally `C88b = 0`.

*References:*
- [Tao's Optimization Constant 88b](https://teorth.github.io/optimizationproblems/constants/88b.html)
- [May15] Maynard, J., *Small gaps between primes*, Ann. of Math. 181 (2015), 383--413.
- [Pol14b] Polymath, D. H. J., *Variants of the Selberg sieve, and bounded intervals
  containing many primes*, Res. Math. Sci. 1 (2014), Art. 12; arXiv:1407.4897.
- [BI17] Baker, R. C., Irving, A. J., *Bounded intervals containing many primes*,
  Math. Z. 286 (2017), 821--841.
- [Sta25] Stadlmann, J., *On primes in arithmetic progressions and bounded gaps between many
  primes*, Adv. Math. 468 (2025), Paper No. 110190; arXiv:2309.00425.
-/

@[expose] public section

open Filter

namespace Constant88b

/-- The gap `p_{n+m} - p_n` between the `(n+m)`-th and `n`-th primes. -/
noncomputable def primeGap (m n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n + m) - Nat.nth Nat.Prime n

/-- `H_m = liminf_n (p_{n+m} - p_n)`, the least limit point of the gaps between primes
`m` apart. -/
noncomputable def H (m : ℕ) : ℝ :=
  liminf (fun n : ℕ => (primeGap m n : ℝ)) atTop

/-- **Tao's Optimization Constant 88b**: the exponent `limsup_m log H_m / m` for bounded gaps
between many primes. The indexing `m + 1` avoids the irrelevant `m = 0` term. -/
@[optimization_constant "88b"]
noncomputable def C88b : ℝ :=
  limsup (fun m : ℕ => Real.log (H (m + 1)) / ((m + 1 : ℕ) : ℝ)) atTop

/-- The trivial lower bound: `0 ≤ C88b`. No positive lower bound is known, and the
prime `k`-tuples conjecture predicts `H_m ≪ m log m`, i.e. `C88b = 0`. -/
@[category research solved, AMS 11]
theorem c88b_lower_bound : 0 ≤ C88b := by
  sorry

/-- The upper bound `3.8075` of Stadlmann [Sta25], improving `4` [May15],
`4 - 28/157` [Pol14b] and `3.815` [BI17]. -/
@[category research solved, AMS 11]
theorem c88b_upper_bound : C88b ≤ 3.8075 := by
  sorry

def c88b_eq.answer : ℝ := sorry

/-- What is the exponent for bounded gaps between many primes? It is conjectured to be `0`;
the known range is `0 ≤ C88b ≤ 3.8075`. -/
@[category research open, question value, AMS 11]
theorem c88b_eq : C88b = c88b_eq.answer := by
  sorry

end Constant88b
