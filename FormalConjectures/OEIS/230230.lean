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
# Partitions $2n = p + q$ with $p$, $q$, $3p - 10$ and $3q + 10$ prime

For $n \ge 1$, $a(n)$ is the number of ways to write $2n = p + q$ with $p$, $q$, $3p - 10$ and
$3q + 10$ all prime.

*References:*
- [A230230](https://oeis.org/A230230)
- Z.-W. Sun, *Conjectures on representations involving primes*, in: M. Nathanson (ed.),
  Combinatorial and Additive Number Theory II, Springer Proc. Math. Stat. **220**, Springer,
  2017, pp. 279–310.
- [arXiv:1211.1588](https://arxiv.org/abs/1211.1588)
-/

@[expose] public section

namespace OeisA230230

/--
Number of ways to write $2n = p + q$ with $p$, $q$, $3p - 10$ and $3q + 10$ all prime.
-/
def a (n : ℕ) : ℕ :=
  ∑ p ∈ Finset.Ico 1 (2 * n),
    if p.Prime ∧ (2 * n - p).Prime ∧ (3 * p - 10).Prime ∧ (3 * (2 * n - p) + 10).Prime then 1
    else 0

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by decide

@[category test, AMS 11]
theorem a_7 : a 7 = 2 := by decide

/--
**Sun's Conjecture (OEIS A230230, Conjecture 2.7(i) of arXiv:1211.1588).** $a(n) > 0$ for all
$n > 3$: for any integer $n > 3$, we can write $2n = p + q$ with $p$, $q$, $3p - 10$ and
$3q + 10$ all prime.

This is stronger than Goldbach's conjecture for even numbers: if $2n = p + q$ with $p$, $q$,
$3p - 10$ and $3q + 10$ all prime, then $6n$ is the sum of the two primes $3p - 10$ and
$3q + 10$. The conjecture has been verified for $2n$ up to $10^9$.
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 3 < n) : 0 < a n := by
  sorry

end OeisA230230
