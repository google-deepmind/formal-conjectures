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
# Representations $n = x + y$ with $x^2 y - 1$ prime

For $n \ge 1$, $a(n)$ is the number of ways to write $n = x + y$ with $x, y > 0$ such that
$x^2 y - 1$ is prime.

*References:*
- [A231633](https://oeis.org/A231633)
- Z.-W. Sun, *Conjectures on representations involving primes*, in: M. Nathanson (ed.),
  Combinatorial and Additive Number Theory II, Springer Proc. Math. Stat. **220**, Springer,
  2017, pp. 279–310.
- [arXiv:1211.1588](https://arxiv.org/abs/1211.1588)
-/

@[expose] public section

namespace OeisA231633

/--
Number of ways to write $n = x + y$ with $x, y > 0$ such that $x^2 y - 1$ is prime.
-/
def a (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.Ico 1 n, if Nat.Prime (x ^ 2 * (n - x) - 1) then 1 else 0

/--
Number of ways to write $n = x + y$ with $x, y > 0$ such that $x^2 y + 1$ is prime.
-/
def b (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.Ico 1 n, if Nat.Prime (x ^ 2 * (n - x) + 1) then 1 else 0

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 3 := by decide

/--
**Sun's Conjecture (OEIS A231633, Conjecture 2.11(i) of arXiv:1211.1588), first part.**
$a(n) > 0$ for all $n > 2$: any integer $n > 2$ can be written as $x + y$ with $x, y > 0$ such
that $x^2 y - 1$ is prime. Verified for $n$ up to $10^9$.
-/
@[category research open, AMS 11]
theorem conjecture_minus (n : ℕ) (hn : 2 < n) : 0 < a n := by
  sorry

/--
**Sun's Conjecture (OEIS A231633, Conjecture 2.11(i) of arXiv:1211.1588), second part.**
Any integer $n > 4$ can be written as $x + y$ with $x, y > 0$ such that $x^2 y + 1$ is prime.
Verified for $n$ up to $10^9$.
-/
@[category research open, AMS 11]
theorem conjecture_plus (n : ℕ) (hn : 4 < n) : 0 < b n := by
  sorry

end OeisA231633
