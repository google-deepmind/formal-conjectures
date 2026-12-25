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
# Sun's conjecture on representations $n = p + q$ with $p + 6$ and $6q \pm 1$ prime

Zhi-Wei Sun conjectured that every integer $n \ge 12$ can be written as $n = p + q$ with
$q > 0$ such that $p$, $p + 6$, $6q - 1$ and $6q + 1$ are all prime (Conjecture 2.4 of his list
of conjectures on representations involving primes). Here $\{p, p + 6\}$ is a sexy prime pair
and $\{6q - 1, 6q + 1\}$ is a twin prime pair. The conjecture implies that there are
infinitely many twin primes and infinitely many sexy primes, and it has been verified for all
$n \le 10^9$.

*References:*
- Z.-W. Sun, *Conjectures on representations involving primes*, in: M. Nathanson (ed.),
  Combinatorial and Additive Number Theory II, Springer Proc. Math. Stat. **220**, Springer,
  2017, pp. 279–310.
- [arXiv:1211.1588](https://arxiv.org/abs/1211.1588)
- [OEIS A199920](https://oeis.org/A199920)
-/

@[expose] public section

namespace SunSexyTwinRepresentation

/--
**Sun's Conjecture 2.4.** Every integer $n \ge 12$ can be written as $n = p + q$ with $q > 0$
such that $p$, $p + 6$, $6q - 1$ and $6q + 1$ are all prime.
-/
@[category research open, AMS 11]
theorem sun_sexy_twin_representation (n : ℕ) (hn : 12 ≤ n) :
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧ p.Prime ∧ (p + 6).Prime ∧
      (6 * q - 1).Prime ∧ (6 * q + 1).Prime := by
  sorry

/-- $12 = 5 + 7$: $5$, $11$, $41$ and $43$ are all prime. -/
@[category test, AMS 11]
theorem sun_sexy_twin_representation_twelve :
    ∃ p q : ℕ, 0 < q ∧ p + q = 12 ∧ p.Prime ∧ (p + 6).Prime ∧
      (6 * q - 1).Prime ∧ (6 * q + 1).Prime :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- $13 = 11 + 2$: $11$, $17$, $11$ and $13$ are all prime. -/
@[category test, AMS 11]
theorem sun_sexy_twin_representation_thirteen :
    ∃ p q : ℕ, 0 < q ∧ p + q = 13 ∧ p.Prime ∧ (p + 6).Prime ∧
      (6 * q - 1).Prime ∧ (6 * q + 1).Prime :=
  ⟨11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- $14 = 7 + 7$: $7$, $13$, $41$ and $43$ are all prime. -/
@[category test, AMS 11]
theorem sun_sexy_twin_representation_fourteen :
    ∃ p q : ℕ, 0 < q ∧ p + q = 14 ∧ p.Prime ∧ (p + 6).Prime ∧
      (6 * q - 1).Prime ∧ (6 * q + 1).Prime :=
  ⟨7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end SunSexyTwinRepresentation
