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
# Primes in short intervals and the Goldwasser--Kilian primality proving algorithm

The Goldwasser--Kilian elliptic curve primality proving (ECPP) algorithm picks random elliptic
curves over $\mathbb{Z}/N\mathbb{Z}$ and needs the group order to be a small factor times a large
prime. The Wikipedia article on elliptic curve primality states two conjectures about primes in
short intervals under which the algorithm is fast on every input.

* If there are constants $c_1, c_2 > 0$ with
  $\pi(x + \sqrt{x}) - \pi(x) \ge c_2 \sqrt{x} / \log^{c_1} x$ for large $x$, then the algorithm
  terminates in expected polynomial time for every input.
* If there are constants $c_1, c_2 > 0$ such that $[x, x + \sqrt{2x}]$ contains more than
  $c_1 \sqrt{x} (\log x)^{-c_2}$ primes for all $x \ge 2$, then the algorithm proves primality of
  $N$ in expected time $O(\log^{10 + c_2} N)$.

*References:*
- [Wikipedia: Elliptic curve primality](https://en.wikipedia.org/wiki/Elliptic_curve_primality),
  section "Complexity and running times". The second conjecture there is attributed to F. Morain,
  *Implementation of the Atkin-Goldwasser-Kilian primality testing algorithm* (1988), which was
  not consulted.
-/

@[expose] public section

open Filter Real

namespace GoldwasserKilian

/--
**Goldwasser--Kilian conjecture on primes in short intervals.**
There are constants $c_1, c_2 > 0$ such that for all sufficiently large $x$,
$\pi(x + \sqrt{x}) - \pi(x) \ge c_2 \sqrt{x} / \log^{c_1} x$, where $\pi(x)$ is the number of
primes smaller than $x$.
-/
@[category research open, AMS 11]
theorem goldwasser_kilian_short_intervals :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ x : ℝ in atTop,
      c₂ * Real.sqrt x / Real.log x ^ c₁ ≤
        {p : ℕ | p.Prime ∧ x ≤ p ∧ (p : ℝ) < x + Real.sqrt x}.ncard := by
  sorry

/--
**Second conjecture of the Goldwasser--Kilian running time analysis.**
There are constants $c_1, c_2 > 0$ such that for every $x \ge 2$ the interval
$[x, x + \sqrt{2x}]$ contains more than $c_1 \sqrt{x} (\log x)^{-c_2}$ primes.
-/
@[category research open, AMS 11]
theorem goldwasser_kilian_short_intervals.variants.sqrt_two_x :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℝ, 2 ≤ x →
      c₁ * Real.sqrt x * Real.log x ^ (-c₂) <
        {p : ℕ | p.Prime ∧ x ≤ p ∧ (p : ℝ) ≤ x + Real.sqrt (2 * x)}.ncard := by
  sorry

end GoldwasserKilian
