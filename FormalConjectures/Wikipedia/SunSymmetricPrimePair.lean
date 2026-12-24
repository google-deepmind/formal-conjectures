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
# Sun's conjecture on primes $p < n$ with $6n - p$ and $6n + p$ prime

Zhi-Wei Sun conjectured that for every integer $n \ge 6$ there is a prime $p < n$ such that
$6n - p$ and $6n + p$ are both prime (Conjecture 2.3 of his list of conjectures on
representations involving primes). Equivalently, $6n$ is the midpoint of two primes
$6n - p$ and $6n + p$ whose common distance $p$ to $6n$ is itself a prime smaller than $n$.
The conjecture has been verified for all $n \le 10^8$.

*References:*
- Z.-W. Sun, *Conjectures on representations involving primes*, in: M. Nathanson (ed.),
  Combinatorial and Additive Number Theory II, Springer Proc. Math. Stat. **220**, Springer,
  2017, pp. 279–310.
- [arXiv:1211.1588](https://arxiv.org/abs/1211.1588)
- [OEIS A219025](https://oeis.org/A219025)
-/

@[expose] public section

namespace SunSymmetricPrimePair

/--
**Sun's Conjecture 2.3.** For every integer $n \ge 6$ there is a prime $p < n$ such that
$6n - p$ and $6n + p$ are both prime.
-/
@[category research open, AMS 11]
theorem sun_symmetric_prime_pair (n : ℕ) (hn : 6 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (6 * n - p).Prime ∧ (6 * n + p).Prime := by
  sorry

/-- For $n = 6$, the prime $p = 5$ works: $36 - 5 = 31$ and $36 + 5 = 41$ are prime. -/
@[category test, AMS 11]
theorem sun_symmetric_prime_pair_six :
    ∃ p : ℕ, p.Prime ∧ p < 6 ∧ (6 * 6 - p).Prime ∧ (6 * 6 + p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- For $n = 7$, the prime $p = 5$ works: $42 - 5 = 37$ and $42 + 5 = 47$ are prime. -/
@[category test, AMS 11]
theorem sun_symmetric_prime_pair_seven :
    ∃ p : ℕ, p.Prime ∧ p < 7 ∧ (6 * 7 - p).Prime ∧ (6 * 7 + p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- For $n = 8$, the prime $p = 5$ works: $48 - 5 = 43$ and $48 + 5 = 53$ are prime. -/
@[category test, AMS 11]
theorem sun_symmetric_prime_pair_eight :
    ∃ p : ℕ, p.Prime ∧ p < 8 ∧ (6 * 8 - p).Prime ∧ (6 * 8 + p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩

end SunSymmetricPrimePair
