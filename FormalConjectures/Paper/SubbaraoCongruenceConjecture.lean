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
# Subbarao's Congruence Conjecture

In 1974, M. V. Subbarao [Su74] studied the primality congruence
$$
  n \sigma(n) \equiv 2 \pmod{\varphi(n)},
$$
where $\sigma(n) = \sum_{d \mid n} d$ is the sum-of-divisors function and $\varphi(n)$ is
Euler's totient function.

Every prime $p$ satisfies this congruence because $p \sigma(p) = p(p + 1) = (p - 1)(p + 2) + 2
\equiv 2 \pmod{\varphi(p)}$. The small non-prime positive integers $n = 1, 4, 6, 22$ also
satisfy it. Subbarao conjectured that no other positive integers satisfy this congruence.

*References:*
- [Su74] M. V. Subbarao, *On two congruences for primality*, Pacific J. Math. 52 (1974),
  261–268, [DOI:10.2140/pjm.1974.52.261](https://doi.org/10.2140/pjm.1974.52.261).
-/

@[expose] public section

namespace SubbaraoCongruenceConjecture

/--
**Subbarao's Congruence Conjecture** ([Su74]).

A positive integer $n \ge 1$ satisfies $n \sigma(n) \equiv 2 \pmod{\varphi(n)}$ if and only if
$n$ is prime or $n \in \{1, 4, 6, 22\}$.
-/
@[category research open, AMS 11]
theorem subbarao_congruence_conjecture (n : ℕ) (hn : 1 ≤ n) :
    n * (∑ d ∈ n.divisors, d) ≡ 2 [MOD n.totient] ↔
      n.Prime ∨ n = 1 ∨ n = 4 ∨ n = 6 ∨ n = 22 := by
  sorry

/-- Every prime number $p$ satisfies Subbarao's congruence $p \sigma(p) \equiv 2 \pmod{\varphi(p)}$. -/
@[category test, AMS 11]
theorem subbarao_congruence_of_prime {p : ℕ} (hp : p.Prime) :
    p * (∑ d ∈ p.divisors, d) ≡ 2 [MOD p.totient] := by
  rw [Nat.totient_prime hp, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  have h1 : 1 ≤ p := hp.one_le
  have heq : p * (1 + p) = (p - 1) * (p + 2) + 2 := by
    zify [h1]
    ring
  rw [heq, Nat.ModEq]
  simp

/-- The four known non-prime positive integers $1, 4, 6, 22$ all satisfy Subbarao's congruence. -/
@[category test, AMS 11]
theorem subbarao_congruence_exceptional :
    (1 * (∑ d ∈ (1 : ℕ).divisors, d) ≡ 2 [MOD (1 : ℕ).totient]) ∧
    (4 * (∑ d ∈ (4 : ℕ).divisors, d) ≡ 2 [MOD (4 : ℕ).totient]) ∧
    (6 * (∑ d ∈ (6 : ℕ).divisors, d) ≡ 2 [MOD (6 : ℕ).totient]) ∧
    (22 * (∑ d ∈ (22 : ℕ).divisors, d) ≡ 2 [MOD (22 : ℕ).totient]) := by
  decide

/-- Composite non-exceptional check: $n = 8$ does not satisfy Subbarao's congruence. -/
@[category test, AMS 11]
theorem subbarao_congruence_eight_false :
    ¬ (8 * (∑ d ∈ (8 : ℕ).divisors, d) ≡ 2 [MOD (8 : ℕ).totient]) := by
  decide

end SubbaraoCongruenceConjecture
