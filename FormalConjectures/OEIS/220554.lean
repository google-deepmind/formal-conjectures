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
# Representations $2n = p + q$ with $p$, $2p + 1$ and $(p - 1)^2 + q^2$ prime

For $n \ge 1$, $a(n)$ is the number of ways to write $2n = p + q$ with $q > 0$ such that $p$,
$2p + 1$ and $(p - 1)^2 + q^2$ are all prime.

*References:*
- [A220554](https://oeis.org/A220554)
- Z.-W. Sun, *Conjectures on representations involving primes*, in: M. Nathanson (ed.),
  Combinatorial and Additive Number Theory II, Springer Proc. Math. Stat. **220**, Springer,
  2017, pp. 279–310.
- [arXiv:1211.1588](https://arxiv.org/abs/1211.1588)
-/

@[expose] public section

namespace OeisA220554

/--
Number of ways to write $2n = p + q$ with $q > 0$ such that $p$, $2p + 1$ and
$(p - 1)^2 + q^2$ are all prime.
-/
def a (n : ℕ) : ℕ :=
  ∑ p ∈ Finset.Ico 1 (2 * n),
    if p.Prime ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime ((p - 1) ^ 2 + (2 * n - p) ^ 2) then 1 else 0

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by decide

/--
**Sun's Conjecture (OEIS A220554, Conjecture 2.13 of arXiv:1211.1588).** $a(n) > 0$ for all
$n > 1$: for any integer $n > 1$, we can write $2n = p + q$ with $q > 0$ such that $p$ is a
Sophie Germain prime (i.e. $p$ and $2p + 1$ are prime) and $(p - 1)^2 + q^2$ is prime.

This has been verified for $n$ up to $2 \cdot 10^8$. It implies that there are infinitely many
Sophie Germain primes.
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 1 < n) : 0 < a n := by
  sorry

end OeisA220554
