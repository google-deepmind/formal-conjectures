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
# $\sum_{k=0}^{n} (-1)^{n+k} k^3 \binom{n}{k} \binom{n+k}{k}^2$

The sequence is
$$a(n) = \sum_{k=0}^{n} (-1)^{n+k} k^3 \binom{n}{k} \binom{n+k}{k}^2.$$
Peter Bala defines
$S_m(n) = \sum_{k=0}^{n} (-1)^{n+k} k^m \binom{n}{k} \binom{n+k}{k}^2$, so that $a = S_3$ and
$S_0$ is the sequence of Apéry numbers (A005258).

*References:*
- [A357559](https://oeis.org/A357559), Peter Bala, 2022.
-/

@[expose] public section

namespace OeisA357559

/-- $a(n) = \sum_{k=0}^{n} (-1)^{n+k} k^3 \binom{n}{k} \binom{n+k}{k}^2$. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1) ^ (n + k) * (k : ℤ) ^ 3 * (n.choose k : ℤ) * ((n + k).choose k : ℤ) ^ 2

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by
  decide

@[category test, AMS 11]
theorem a_1 : a 1 = 4 := by
  decide

@[category test, AMS 11]
theorem a_2 : a 2 = 270 := by
  decide

@[category test, AMS 11]
theorem a_3 : a 3 = 8448 := by
  decide

@[category test, AMS 11]
theorem a_4 : a 4 = 192000 := by
  decide

/-- Bala's sum $b(m, n) = S_m(n) = \sum_{k=0}^{n} (-1)^{n+k} k^m \binom{n}{k}
\binom{n+k}{k}^2$, so that $a = S_3$. -/
def b (m n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1) ^ (n + k) * (k : ℤ) ^ m * (n.choose k : ℤ) * ((n + k).choose k : ℤ) ^ 2

@[category test, AMS 11]
theorem b_three : b 3 = a := rfl

/--
"Define S_m(n) = Sum_{k = 0..n} (-1)^(n+k)*k^m*binomial(n,k)*binomial(n+k,k)^2, so that
S_0(n) = A005258(n), one type of Apéry numbers. [...] Conjectures:
1) S_2(2*n) is divisible by n^2*(2*n + 1)^2."
- Peter Bala, Oct 06 2022.

Here $S_m(n)$ is `b m n`. Proved by Wentao Li, with AI assistance. The proof shows
$n^2(n+1)^2 \mid 2S_2(n)$ for every $n$ and applies it at $2n$. This gives the stronger
$2n^2(2n+1)^2 \mid S_2(2n)$.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-17-000001"]
theorem conjecture_one (n : ℕ) : (n : ℤ) ^ 2 * (2 * n + 1) ^ 2 ∣ b 2 (2 * n) := by
  sorry

/--
"Conjecture: 3*a(2*n) == 0 ( mod n^2*(2*n + 1)^3 )."
- Peter Bala, Oct 04 2022.

Proved by Wentao Li, with AI assistance. The proof shows $n^2(n+1)^3 \mid 6a(n)$ for every $n$
and applies it at $2n$. This gives the stronger $2n^2(2n+1)^3 \mid 3a(2n)$.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-17-000001"]
theorem formula_conjecture (n : ℕ) : (n : ℤ) ^ 2 * (2 * n + 1) ^ 3 ∣ 3 * a (2 * n) := by
  sorry

end OeisA357559

end
