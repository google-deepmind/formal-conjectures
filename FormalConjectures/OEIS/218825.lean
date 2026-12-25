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
# Representations $2n - 1 = p + 2q$ with $p$, $q$ and $p^2 + 60q^2$ prime

For $n \ge 1$, $a(n)$ is the number of ways to write $2n - 1 = p + 2q$ with $p$, $q$ and
$p^2 + 60q^2$ all prime.

*References:*
- [A218825](https://oeis.org/A218825)
- Z.-W. Sun, *Conjectures on representations involving primes*, in: M. Nathanson (ed.),
  Combinatorial and Additive Number Theory II, Springer Proc. Math. Stat. **220**, Springer,
  2017, pp. 279–310.
- [arXiv:1211.1588](https://arxiv.org/abs/1211.1588)
-/

@[expose] public section

namespace OeisA218825

/--
Number of ways to write $2n - 1 = p + 2q$ with $p$, $q$ and $p^2 + 60q^2$ all prime.
-/
def a (n : ℕ) : ℕ :=
  ∑ q ∈ Finset.Ico 1 n,
    if (2 * n - 1 - 2 * q).Prime ∧ q.Prime ∧ ((2 * n - 1 - 2 * q) ^ 2 + 60 * q ^ 2).Prime then 1
    else 0

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_9 : a 9 = 3 := by set_option maxRecDepth 100000 in decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 1 := by set_option maxRecDepth 100000 in decide +kernel

/--
**Sun's Conjecture (OEIS A218825, Conjecture 2.8 of arXiv:1211.1588).** $a(n) > 0$ for all
$n > 8$: for any integer $n > 8$, we can write $2n - 1 = p + 2q$ with $p$, $q$ and
$p^2 + 60q^2$ all prime.

This conjecture is stronger than Lemoine's conjecture. It has been verified for $2n - 1$ up to
$10^9$.
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 8 < n) : 0 < a n := by
  sorry

end OeisA218825
