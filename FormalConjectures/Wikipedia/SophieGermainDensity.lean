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
# The density of Sophie Germain primes

A prime $p$ is a *Sophie Germain prime* if $2p + 1$ is also prime. The prime $2p + 1$ is then a
*safe prime*. Sophie Germain primes and safe primes have applications in public key cryptography and primality
testing, so their density matters for how quickly such primes can be found.

`Dickson.infinite_safe_primes` states that there are infinitely many Sophie Germain primes. This
file states the Hardy--Littlewood type prediction for their number, which refines it:
the number of Sophie Germain primes up to $x$ is asymptotic to $2 C_2\, x / (\log x)^2$, where
$C_2 = \prod_{p > 2} \frac{p (p - 2)}{(p - 1)^2} \approx 0.660161$ is the twin prime constant.

The source calls this a heuristic estimate. It is not a theorem, and the infinitude of Sophie
Germain primes is itself open.

*References:*
- [Wikipedia: Safe and Sophie Germain primes](https://en.wikipedia.org/wiki/Safe_and_Sophie_Germain_primes),
  section "Infinitude and density". It cites V. Shoup, *A Computational Introduction to Number
  Theory and Algebra* (2009), Section 5.5.5, and P. Ribenboim, *Fermat's Last Theorem for
  Amateurs* (1999), p. 141. Ribenboim's book was not consulted.
- Victor Shoup, *A Computational Introduction to Number Theory and Algebra*, version 2,
  §5.5.5, Conjecture 5.24, [PDF](https://www.shoup.net/ntb/ntb-v2_1.pdf#page=140).
-/

@[expose] public section

open Filter Real
open scoped Asymptotics

namespace SophieGermainDensity

/-- The twin prime constant $C_2 = \prod_{p > 2} \frac{p (p - 2)}{(p - 1)^2} \approx 0.660161$,
where $p$ ranges over the odd primes. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2

/--
**Hardy--Littlewood type prediction for Sophie Germain primes.**
The number of primes $p \le x$ such that $2p + 1$ is prime is asymptotic to
$2 C_2\, x / (\log x)^2$, where $C_2$ is the twin prime constant.
-/
@[category research open, AMS 11]
theorem sophie_germain_asymptotic :
    (fun x : ℝ => ({p : ℕ | p.Prime ∧ (2 * p + 1).Prime ∧ (p : ℝ) ≤ x}.ncard : ℝ))
      ~[atTop] fun x : ℝ => 2 * twinPrimeConstant * x / Real.log x ^ 2 := by
  sorry

end SophieGermainDensity
