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
# Writing $n = x + y$ with $x^2 + 3xy + y^2$ prime

$a(n)$ is the number of ways to write $n = x + y$ with $0 < x \le y$ such that
$x^2 + 3xy + y^2$ is prime.

*References:*
- [A218654](https://oeis.org/A218654)
- Zhi-Wei Sun, *Conjectures involving primes and quadratic forms*,
  [arXiv:1211.1588](https://arxiv.org/abs/1211.1588)
-/

@[expose] public section

namespace OeisA218654

/-- The number of ways to write $n = x + y$ with $0 < x \le y$ and $x^2 + 3xy + y^2$ prime.
Since $x \le y$ and $x + y = n$, the summand $x$ ranges over $1, \dots, \lfloor n/2 \rfloor$
and $y = n - x$. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n / 2)).filter fun x => (x ^ 2 + 3 * x * (n - x) + (n - x) ^ 2).Prime).card

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 2 := by decide

@[category test, AMS 11]
theorem a_11 : a 11 = 4 := by decide

@[category test, AMS 11]
theorem a_12 : a 12 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_19 : a 19 = 6 := by decide +kernel

/--
$a(n) > 0$ for all $n \ge 2$, i.e. every integer $n \ge 2$ can be written as $x + y$ with
$0 < x \le y$ such that $x^2 + 3xy + y^2$ is prime.
- Zhi-Wei Sun, Nov 03 2012
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 2 ≤ n) : 0 < a n := by
  sorry

/--
Every integer $n \ge 2$ can be written as $x + y$ with $0 < x \le y$ such that
$x^2 + 3xy + y^2$ is prime.
This is `conjecture` stated without the counting function `a`.
-/
@[category research open, AMS 11]
theorem conjecture.variants.exists (n : ℕ) (hn : 2 ≤ n) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ x + y = n ∧ (x ^ 2 + 3 * x * y + y ^ 2).Prime := by
  sorry

end OeisA218654
