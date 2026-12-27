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
# Sun's conjecture on representations $n = x + y$ with $x^3 + 2y^3$ prime

Zhi-Wei Sun conjectured that every positive integer $n$ can be written as $n = x + y$ with
$x, y \ge 0$ such that $x^3 + 2y^3$ is prime (Conjecture 2.23 of his list of conjectures on
representations involving primes). The conjecture has been verified for all $n \le 10^8$.
Heath-Brown proved in 2001 that there are infinitely many primes of the form $x^3 + 2y^3$.

*References:*
- Z.-W. Sun, *Conjectures on representations involving primes*, in: M. Nathanson (ed.),
  Combinatorial and Additive Number Theory II, Springer Proc. Math. Stat. **220**, Springer,
  2017, pp. 279–310.
- [arXiv:1211.1588](https://arxiv.org/abs/1211.1588)
- [OEIS A220413](https://oeis.org/A220413)
-/

@[expose] public section

namespace SunCubePlusTwiceCube

/--
**Sun's Conjecture 2.23.** Every positive integer $n$ can be written as $n = x + y$ with
$x, y \ge 0$ such that $x^3 + 2y^3$ is prime.
-/
@[category research open, AMS 11]
theorem sun_cube_plus_twice_cube (n : ℕ) (hn : 0 < n) :
    ∃ x y : ℕ, x + y = n ∧ (x ^ 3 + 2 * y ^ 3).Prime := by
  sorry

/-- $1 = 0 + 1$ and $0 + 2 \cdot 1 = 2$ is prime. -/
@[category test, AMS 11]
theorem sun_cube_plus_twice_cube_one :
    ∃ x y : ℕ, x + y = 1 ∧ (x ^ 3 + 2 * y ^ 3).Prime :=
  ⟨0, 1, by norm_num, by norm_num⟩

/-- $2 = 1 + 1$ and $1 + 2 \cdot 1 = 3$ is prime. -/
@[category test, AMS 11]
theorem sun_cube_plus_twice_cube_two :
    ∃ x y : ℕ, x + y = 2 ∧ (x ^ 3 + 2 * y ^ 3).Prime :=
  ⟨1, 1, by norm_num, by norm_num⟩

/-- $3 = 1 + 2$ and $1 + 2 \cdot 8 = 17$ is prime. -/
@[category test, AMS 11]
theorem sun_cube_plus_twice_cube_three :
    ∃ x y : ℕ, x + y = 3 ∧ (x ^ 3 + 2 * y ^ 3).Prime :=
  ⟨1, 2, by norm_num, by norm_num⟩

end SunCubePlusTwiceCube
