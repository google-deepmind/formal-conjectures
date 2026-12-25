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
# Writing $n = x^2 + y$ with $2xy - 1$ prime

$a(n)$ is the number of ways to write $n = x^2 + y$ with $x, y > 0$ such that $2xy - 1$ is prime.

*References:*
- [A220272](https://oeis.org/A220272)
- Zhi-Wei Sun, *Conjectures involving primes and quadratic forms*,
  [arXiv:1211.1588](https://arxiv.org/abs/1211.1588)
-/

@[expose] public section

namespace OeisA220272

open Filter

/-- The number of ways to write $n = x^2 + y$ with $x, y > 0$ and $2xy - 1$ prime.
Here $x$ ranges over the positive integers with $x^2 < n$, and $y = n - x^2$. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun x => x * x < n ∧ (2 * x * (n - x * x) - 1).Prime).card

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide

@[category test, AMS 11]
theorem a_10 : a 10 = 3 := by decide

@[category test, AMS 11]
theorem a_18 : a 18 = 1 := by decide

/--
$a(n) > 0$ for all $n > 2$, i.e. every integer $n > 2$ can be written as $x^2 + y$ with
$x, y > 0$ such that $2xy - 1$ is prime.
This has been verified for $n$ up to $3 \cdot 10^9$.
- Zhi-Wei Sun, Dec 09 2012
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 2 < n) : 0 < a n := by
  sorry

/--
Every integer $n > 2$ can be written as $x^2 + y$ with $x, y > 0$ such that $2xy - 1$ is prime.
This is `conjecture` stated without the counting function `a`.
-/
@[category research open, AMS 11]
theorem conjecture.variants.exists (n : ℕ) (hn : 2 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y = n ∧ (2 * x * y - 1).Prime := by
  sorry

/--
A refinement: every integer $n > 2$ can be written as $x^2 + y$ with $0 < x \le y$ such that
$2xy - 1$ is prime.
- Zhi-Wei Sun
-/
@[category research open, AMS 11]
theorem conjecture.variants.le (n : ℕ) (hn : 2 < n) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ x ^ 2 + y = n ∧ (2 * x * y - 1).Prime := by
  sorry

/--
For each positive integer $m$ and each $r \in \{1, -1\}$, every sufficiently large integer $n$
can be written as $x^2 + y$ with $x, y > 0$ such that $mxy + r$ is prime.
- Zhi-Wei Sun
-/
@[category research open, AMS 11]
theorem conjecture.variants.general (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∀ᶠ n in atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y = n ∧
      Prime ((m * x * y : ℤ) + r) := by
  sorry

/--
The case $(m, r) = (2, 1)$ of `conjecture.variants.general` with an explicit bound: every integer
$n > 488$ can be written as $x^2 + y$ with $x, y > 0$ such that $2xy + 1$ is prime.
- Zhi-Wei Sun
-/
@[category research open, AMS 11]
theorem conjecture.variants.two_mul_add_one (n : ℕ) (hn : 488 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y = n ∧ (2 * x * y + 1).Prime := by
  sorry

end OeisA220272
