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
# Mathoverflow 294527

Are concatenations of two consecutive Mersenne numbers which are congruent to $6 \bmod 7$
necessarily composite?

Let $c(n)$ be the integer whose decimal representation is the decimal representation of
$2^n - 1$ followed by that of $2^{n-1} - 1$; for example $c(12) = 40952047$. Among the values of
$c(n)$ that are prime, every residue modulo $7$ occurs except $6$.

*References:*
- [mathoverflow/294527](https://mathoverflow.net/questions/294527)
- [OEIS A298613](https://oeis.org/A298613)
- [OEIS A301806](https://oeis.org/A301806)
-/

@[expose] public section

namespace Mathoverflow294527

/--
The integer $c(n)$ formed by concatenating the decimal representations of $2^n - 1$ and
$2^{n-1} - 1$.
-/
def concatMersenne (n : ℕ) : ℕ :=
  (2 ^ n - 1) * 10 ^ (Nat.digits 10 (2 ^ (n - 1) - 1)).length + (2 ^ (n - 1) - 1)

/-- $c(12) = 40952047$. -/
@[category test, AMS 11]
theorem concatMersenne_twelve : concatMersenne 12 = 40952047 := by decide +kernel

/--
Are concatenations of two consecutive Mersenne numbers which are congruent to $6 \bmod 7$
necessarily composite? That is, for every $n \ge 2$, if $c(n) \equiv 6 \pmod 7$, is $c(n)$
composite?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_294527 :
    ∀ n : ℕ, 2 ≤ n → concatMersenne n % 7 = 6 → ¬ (concatMersenne n).Prime := by
  sorry

end Mathoverflow294527
