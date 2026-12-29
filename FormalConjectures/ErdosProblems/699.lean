/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 699

*References:*
 * [erdosproblems.com/699](https://www.erdosproblems.com/699)
 * [ErSz78] Erdős, P. and Szekeres, G., _Some number theoretic problems on binomial
   coefficients_. Austral. Math. Soc. Gaz. **5** (1978), 97-99.
 * [Le26] Lee, P., _Erdős Problem 699 in Lean: every counterexample has
   $n \le j^2$_ (2026).
   [github.com/Paulee314/erdos699-lean](https://github.com/Paulee314/erdos699-lean)
 * [PALOMAR-2026-10-27-000020](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-27-000020&version=1)
 * [Sh26] Shaik, A., _Erdős 699, $i = 3$: counterexamples need a large power of 2 at $n$, $n - 1$, or $n - 2$_ (2026). [doi:10.5281/zenodo.25439464](https://doi.org/10.5281/zenodo.25439464), [github.com/arshad3e/erdos-699-index-3](https://github.com/arshad3e/erdos-699-index-3)
-/

@[expose] public section

namespace Erdos699

set_option linter.style.formal_proof_palomar false in
/-- Sylvester and Schur: for $1 \le i \le n/2$ there is a prime $p > i$ dividing `n.choose i`. -/
@[category research solved, AMS 11, formal_proof using lean4 at "https://github.com/AllenGrahamHart/FormalConjectures-Bench/blob/482dacc4d9335240f26218cdc62032da3100392b/formalizations/erdos699/Erdos699Formalization.lean#L7679"]
theorem sylvester_schur (n i : ℕ) (hi : 1 ≤ i) (hi_half : i ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  sorry

/--
**Erdős Problem 699.** Is it true that for every $1 \le i < j \le n / 2$ there exists a prime
$p \ge i$ with $p \mid \gcd\big(\binom{n}{i}, \binom{n}{j}\big)$?
-/
@[category research open, question, AMS 11]
theorem erdos_699 :
    ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  sorry

/--
Erdős Problem 699 holds when $j^2 < n$; equivalently, every counterexample has $n \le j^2$.

Erdős and Szekeres [ErSz78] showed that
$\gcd\big(\binom{n}{i}, \binom{n}{j}\big) \ge \binom{n}{i} / \binom{j}{i} \ge (n/j)^i$.
If every prime factor of the gcd were below $i$, then the gcd would be at most $n^{i/2}$, since
$p^{v_p \binom{n}{i}} \le n$ for every prime $p$ (Kummer) and there are at most $i/2$ primes
below $i$. Together these give $n \le j^2$. See [Le26].
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-27-000020"]
theorem erdos_699.variants.of_sq_lt :
    ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      j ^ 2 < n →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  sorry

/-- Erdős and Szekeres conjectured that, apart from a finite exceptional set of triples `(n, i, j)`,
one can always take `p > i` in the prime divisor statement. -/
@[category research open, question, AMS 11]
theorem erdos_szekeres_strengthening :
    ∃ E : Finset (ℕ × ℕ × ℕ), ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      (n, i, j) ∉ E →
      ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
For $i = 3$, any counterexample $(n, 3, j)$ to Erdős Problem 699 with $3 < j \le n / 2$ must have
a large power of $2$ dividing one of $n$, $n - 1$, or $n - 2$: specifically, there exists $e$ such
that $2^e \mid n$, $2^e \mid n - 1$, or $2^e \mid n - 2$ and $16(n - 1)^3 \le 27(2^e)^4$.
See [Sh26].
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/arshad3e/erdos-699-index-3/blob/4aeea26a23bcfc5eeb54d11247fbb6c90242ed29/lean/Erdos699/Shape.lean#L253"]
theorem erdos_699.variants.three_shape (n j : ℕ) (hj : 3 < j) (hjn : j ≤ n / 2)
    (hce : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (Nat.choose n 3) (Nat.choose n j)) :
    ∃ e, (2 ^ e ∣ n ∨ 2 ^ e ∣ n - 1 ∨ 2 ^ e ∣ n - 2) ∧ 16 * (n - 1) ^ 3 ≤ 27 * (2 ^ e) ^ 4 := by
  sorry

end Erdos699
