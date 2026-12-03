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
# $\sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k}^2 \, b(n-1, k)$

Let
$$b(m, k) = \sum_{i=0}^{k} \binom{m}{i}^2 \binom{m+k-i}{k-i}$$
be the square array A108625. The sequence is
$$a(n) = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k}^2 \, b(n-1, k),$$
where $b(-1, 0) = 1$, so that $a(0) = 1$. It is a variant of the Apéry numbers
$\sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k}^2$ (A005259).

*References:*
- [A376465](https://oeis.org/A376465), Peter Bala, 2024.
- [A108625](https://oeis.org/A108625)
- [A005259](https://oeis.org/A005259)
- [Su26] L.-H. Su, "Binomial-Kernel Supercongruences and Laurent Constant-Term Identities,"
  preprint (2026), [doi:10.5281/zenodo.23980342](https://doi.org/10.5281/zenodo.23980342).
-/

@[expose] public section

namespace OeisA376465

/-- The square array $b(m, k) = \sum_{i=0}^{k} \binom{m}{i}^2 \binom{m+k-i}{k-i}$ of
[A108625](https://oeis.org/A108625). -/
def b (m k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), m.choose i ^ 2 * (m + k - i).choose (k - i)

/-- $a(n) = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k}^2 b(n-1, k)$. At $n = 0$ the factor
$b(-1, 0) = 1$ is `b 0 0 = 1`, with the same value. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * (n + k).choose k ^ 2 * b (n - 1) k

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by
  decide

@[category test, AMS 11]
theorem a_1 : a 1 = 5 := by
  decide

@[category test, AMS 11]
theorem a_2 : a 2 = 289 := by
  decide

@[category test, AMS 11]
theorem a_3 : a 3 = 32909 := by
  decide

@[category test, AMS 11]
theorem a_4 : a 4 = 4846001 := by
  decide

/--
"The sequence of Apéry numbers A005259 defined by A005259(n) = Sum_{k = 0..n}
binomial(n, k)^2*binomial(n+k, k)^2 satisfies the pair of supercongruences
1) A005259(n*p^r) == A005259(n*p^(r-1)) (mod p^(3*r)) for all primes p >= 5 and all positive
integers n and r
[...]
We conjecture that the present sequence satisfies the same pair of supercongruences."
- Peter Bala, Sep 25 2024.

For $a$, the first congruence says $a(np^r) \equiv a(np^{r-1}) \pmod{p^{3r}}$ for every prime
$p \ge 5$ and all $n, r \ge 1$.

Proved by Wentao Li, with AI assistance, by the methods of Gessel, Beukers, Straub and
Kheyri–Hadweni. [Su26, Theorem 4.1] gives a different proof.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000112"]
theorem conjecture_1 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  sorry

/--
"The sequence of Apéry numbers A005259 defined by A005259(n) = Sum_{k = 0..n}
binomial(n, k)^2*binomial(n+k, k)^2 satisfies the pair of supercongruences
[...]
2) A005259(n*p^r - 1) == A005259(n*p^(r-1) - 1) (mod p^(3*r)) for all primes p >= 5 and all
positive integers n and r.
We conjecture that the present sequence satisfies the same pair of supercongruences."
- Peter Bala, Sep 25 2024.

For $a$, the second congruence says $a(np^r - 1) \equiv a(np^{r-1} - 1) \pmod{p^{3r}}$ for
every prime $p \ge 5$ and all $n, r \ge 1$. The conjecture is false. For example, it fails for
$p = 5$, $n = 2$ and $r = 1$, since $a(9) \not\equiv a(1) \pmod{125}$.

Disproved by Wentao Li, with AI assistance. [Su26, Section 4.2] gives the same counterexample.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000112"]
theorem conjecture_2 : ¬ ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 0 < n → 0 < r →
    a (n * p ^ r - 1) ≡ a (n * p ^ (r - 1) - 1) [MOD p ^ (3 * r)] := by
  sorry

end OeisA376465

end
