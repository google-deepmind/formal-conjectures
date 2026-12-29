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
# $\sum_{k=0}^{n} \binom{n+k-1}{k}^2 \binom{2n-2k}{n-k} \binom{2k}{k}$

The sequence is
$$a(n) = \sum_{k=0}^{n} \binom{n+k-1}{k}^2 \binom{2n-2k}{n-k} \binom{2k}{k}.$$
It is a variant of the Domb numbers (A002895), where $\binom{n}{k}^2$ is replaced by
$\binom{n+k-1}{k}^2$.

*References:*
- [A364111](https://oeis.org/A364111), Peter Bala, 2023.
- [OS13] R. Osburn and B. Sahu, *A supercongruence for generalized Domb numbers*,
  [arXiv:1201.6195](https://arxiv.org/abs/1201.6195), *Funct. Approx. Comment. Math.* **48**
  (2013), 29–36.
-/

@[expose] public section

namespace OeisA364111

/-- $a(n) = \sum_{k=0}^{n} \binom{n+k-1}{k}^2 \binom{2n-2k}{n-k} \binom{2k}{k}$. At
$n = k = 0$ the factor $\binom{-1}{0} = 1$ is `Nat.choose 0 0 = 1`, with the same value. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1),
    (n + k - 1).choose k ^ 2 * (2 * n - 2 * k).choose (n - k) * (2 * k).choose k

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by
  decide

@[category test, AMS 11]
theorem a_1 : a 1 = 4 := by
  decide

@[category test, AMS 11]
theorem a_2 : a 2 = 76 := by
  decide

@[category test, AMS 11]
theorem a_3 : a 3 = 2560 := by
  decide

@[category test, AMS 11]
theorem a_4 : a 4 = 106060 := by
  decide

/-- Bala's sum $b_{A,B,C}(n) = \sum_{k=0}^{n} \binom{n+k-1}{k}^A \binom{2n-2k}{n-k}^B
\binom{2k}{k}^C$, so that $a = b_{2,1,1}$. -/
def b (A B C n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1),
    (n + k - 1).choose k ^ A * (2 * n - 2 * k).choose (n - k) ^ B * (2 * k).choose k ^ C

@[category test, AMS 11]
theorem b_two_one_one : b 2 1 1 = a := by
  funext n
  simp [a, b]

/--
"The supercongruences A002895(n*p^r) == A002895(n*p^(r-1)) (mod p^(3*r)) hold for all primes
p >= 5 and positive integers n and r (see Osburn and Sahu). We conjecture that the present
sequence satisfies the same supercongruences."
- Peter Bala, Jul 07 2023.

Proved by Wentao Li, with AI assistance, by Coster's method as used by Osburn and Sahu
[OS13].
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000004"]
theorem conjecture {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  sorry

/--
"More generally, let A >= 2, B and C be positive integers. Then we conjecture that the sequence
whose terms are given by Sum_{k = 0..n} binomial(n+k-1,k)^A * binomial(2*n-2*k,n-k)^B *
binomial(2*k,k)^C also satisfies the same supercongruences."
- Peter Bala, Jul 07 2023.

Proved by Wentao Li, with AI assistance, by Coster's method as used by Osburn and Sahu.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000004"]
theorem conjecture_general {A B C : ℕ} (hA : 2 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    b A B C (n * p ^ r) ≡ b A B C (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  sorry

end OeisA364111

end
