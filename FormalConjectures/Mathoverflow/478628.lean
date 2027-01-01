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
# MathOverflow 478628: Parity of $(2^{\varphi(n)} - 1) \bmod n^2$

For odd $n$, let $J(n) = (2^{\varphi(n)} - 1) \bmod n^2$. The value $J(n)$ is divisible by $n$, and
$J(n) = 0$ exactly when $n$ is a Wieferich number. The question studies the parity of $J(n)$.

For odd $r > 1$, three statements were conjectured:
1. $J((2^r + 1)/3)$ is odd. This is solved.
2. $(2^r + 1)/3$ has a prime factor $q$ such that $J(q)$ is odd. This remains open.
3. For every integer $m > 2$, $J(2^m - 1)$ is even. This is solved.

They were checked for $m, r \le 210$. A proof of the second conjecture would give infinitely many
non-Wieferich primes.

*References:*
- [MathOverflow 478628](https://mathoverflow.net/questions/478628).
-/

@[expose] public section

namespace Mathoverflow478628

/-- $J(n) = (2^{\varphi(n)} - 1) \bmod n^2$. -/
def J (n : ℕ) : ℕ := (2 ^ n.totient - 1) % n ^ 2

/-- For $r = 3$, $(2^3 + 1)/3 = 3$ and $J(3) = (2^2 - 1) \bmod 9 = 3$, which is odd. -/
@[category test, AMS 11]
theorem J_three : J ((2 ^ 3 + 1) / 3) = 3 := by
  decide

/--
Conjecture: for every odd integer $r > 1$, some prime factor $q$ of $(2^r + 1)/3$ has $J(q)$ odd.
-/
@[category research open, AMS 11]
theorem mathoverflow_478628 (r : ℕ) (hr : Odd r) (h1 : 1 < r) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (2 ^ r + 1) / 3 ∧ Odd (J q) := by
  sorry

/--
Solved: for every odd integer $r > 1$, $J((2^r + 1)/3)$ is odd.
-/
@[category research solved, AMS 11]
theorem mathoverflow_478628.variants.odd_parity (r : ℕ) (hr : Odd r) (h1 : 1 < r) :
    Odd (J ((2 ^ r + 1) / 3)) := by
  sorry

/--
Solved: for every integer $m > 2$, $J(2^m - 1)$ is even.
-/
@[category research solved, AMS 11]
theorem mathoverflow_478628.variants.mersenne (m : ℕ) (hm : 2 < m) :
    Even (J (2 ^ m - 1)) := by
  sorry

end Mathoverflow478628
