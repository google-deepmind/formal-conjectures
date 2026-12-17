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
# Iterating a map based on distinct prime factors

Let $\omega(x)$ be the number of distinct prime divisors of $x$. The sequence
[A401848](https://oeis.org/A401848) starts at $30$ and iterates
$f(x) = x^{\omega(x)-1}+1$. A positive power of a prime maps to $2$, which is fixed.

*References:*
- [A401848](https://oeis.org/A401848)
- [A001221](https://oeis.org/A001221)
- [A246655](https://oeis.org/A246655)
-/

@[expose] public section

namespace OeisA401848

/-- One step of the iteration. For $x \ge 2$ the exponent is nonnegative. -/
def step (x : ℕ) : ℕ := x ^ (x.primeFactors.card - 1) + 1

/-- The orbit of $30$ starts at index one. We set $a(0) = 0$ outside the OEIS range. -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => step^[n] 30

@[category test, AMS 11]
theorem a_1 : a 1 = 30 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 901 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 902 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 813605 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 661953096026 := by decide +kernel

/-- The only distinct prime divisor of $p^r$ for $r>0$ is $p$. -/
@[category API, AMS 11]
theorem step_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 0 < r) : step (p ^ r) = 2 := by
  simp [step, Nat.primeFactors_prime_pow hr.ne' hp]

/-- The smallest allowed starting value is fixed. -/
@[category test, AMS 11]
theorem step_two : step 2 = 2 := by decide +kernel

/-- The repeated prime factor in $12 = 2^2 \cdot 3$ is counted only once. -/
@[category test, AMS 11]
theorem step_twelve : step 12 = 13 := by decide +kernel

/--
"Conjecture: For every integer k >= 2, the orbit starting at k eventually reaches 2."
-/
@[category research open, AMS 11]
theorem orbit_reaches_two (k : ℕ) (hk : 2 ≤ k) : ∃ m : ℕ, step^[m] k = 2 := by
  sorry

end OeisA401848
