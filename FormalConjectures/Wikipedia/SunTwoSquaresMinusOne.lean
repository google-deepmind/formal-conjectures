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
# Sun's conjecture on representations $n = p + q$ with $2p^2 - 1$ and $2q^2 - 1$ prime

Zhi-Wei Sun conjectured that every integer $n > 3$ can be written as $n = p + q$ with $q > 0$
such that $p$, $2p^2 - 1$ and $2q^2 - 1$ are all prime (Conjecture 2.9 of his list of
conjectures on representations involving primes). Each of $7$, $12$, $68$ and $330$ has a
unique such representation, and the conjecture has been verified for all $n \le 10^9$.

*References:*
- Z.-W. Sun, *Conjectures on representations involving primes*, in: M. Nathanson (ed.),
  Combinatorial and Additive Number Theory II, Springer Proc. Math. Stat. **220**, Springer,
  2017, pp. 279–310.
- [arXiv:1211.1588](https://arxiv.org/abs/1211.1588)
- [OEIS A230351](https://oeis.org/A230351)
-/

@[expose] public section

namespace SunTwoSquaresMinusOne

/--
**Sun's Conjecture 2.9.** Every integer $n > 3$ can be written as $n = p + q$ with $q > 0$
such that $p$, $2p^2 - 1$ and $2q^2 - 1$ are all prime.
-/
@[category research open, AMS 11]
theorem sun_two_squares_minus_one (n : ℕ) (hn : 3 < n) :
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧ p.Prime ∧ (2 * p ^ 2 - 1).Prime ∧
      (2 * q ^ 2 - 1).Prime := by
  sorry

/-- $4 = 2 + 2$: $2$, $2 \cdot 4 - 1 = 7$ and $7$ are prime. -/
@[category test, AMS 11]
theorem sun_two_squares_minus_one_four :
    ∃ p q : ℕ, 0 < q ∧ p + q = 4 ∧ p.Prime ∧ (2 * p ^ 2 - 1).Prime ∧
      (2 * q ^ 2 - 1).Prime :=
  ⟨2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- $7 = 3 + 4$: $3$, $2 \cdot 9 - 1 = 17$ and $2 \cdot 16 - 1 = 31$ are prime. -/
@[category test, AMS 11]
theorem sun_two_squares_minus_one_seven :
    ∃ p q : ℕ, 0 < q ∧ p + q = 7 ∧ p.Prime ∧ (2 * p ^ 2 - 1).Prime ∧
      (2 * q ^ 2 - 1).Prime :=
  ⟨3, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- $12 = 2 + 10$: $2$, $2 \cdot 4 - 1 = 7$ and $2 \cdot 100 - 1 = 199$ are prime. -/
@[category test, AMS 11]
theorem sun_two_squares_minus_one_twelve :
    ∃ p q : ℕ, 0 < q ∧ p + q = 12 ∧ p.Prime ∧ (2 * p ^ 2 - 1).Prime ∧
      (2 * q ^ 2 - 1).Prime :=
  ⟨2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end SunTwoSquaresMinusOne
