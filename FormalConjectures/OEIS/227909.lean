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
# Representations $2n = p + q$ with $p$, $q$ and $(p - 1)(q + 1) - 1$ prime

For $n \ge 1$, $a(n)$ is the number of ways to write $2n = p + q$ with $p$, $q$ and
$(p - 1)(q + 1) - 1$ all prime.

*References:*
- [A227909](https://oeis.org/A227909)
- Z.-W. Sun, *Conjectures on representations involving primes*, in: M. Nathanson (ed.),
  Combinatorial and Additive Number Theory II, Springer Proc. Math. Stat. **220**, Springer,
  2017, pp. 279–310.
- [arXiv:1211.1588](https://arxiv.org/abs/1211.1588)
-/

@[expose] public section

namespace OeisA227909

/--
Number of ways to write $2n = p + q$ with $p$, $q$ and $(p - 1)(q + 1) - 1$ all prime.
-/
def a (n : ℕ) : ℕ :=
  ∑ p ∈ Finset.Ico 1 (2 * n),
    if p.Prime ∧ (2 * n - p).Prime ∧ ((p - 1) * (2 * n - p + 1) - 1).Prime then 1 else 0

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 2 := by decide

/--
**Gérard–Sun Conjecture (OEIS A227909, Conjecture 2.15 of arXiv:1211.1588).** $a(n) > 0$ for
all $n > 1$: for any integer $n > 1$, we can write $2n = p + q$ with $p$, $q$ and
$(p - 1)(q + 1) - 1$ all prime.

This is stronger than Goldbach's conjecture for even numbers, and it implies A. Murthy's
conjecture for even numbers. It has been verified for $n$ up to $10^9$.
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 1 < n) : 0 < a n := by
  sorry

end OeisA227909
