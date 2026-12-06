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
# Row polynomials of a $q$-series expansion

For $n \ge 1$ put $x = 1 + q$ and
$$R(n, q) = \sum_{k=0}^{n-1} x^{k^2} \prod_{j=k+1}^{n-1} \left(x^{2j} - 1\right).$$
This is a polynomial in $q$ of degree $n(n-1)$. Row $n$ of the table lists its coefficients of
$q^0, q^1, \dots, q^{n(n-1)}$. The first rows are $R(1, q) = 1$, $R(2, q) = 1 + 3q + q^2$ and
$R(3, q) = 1 + 8q + 24q^2 + 30q^3 + 20q^4 + 7q^5 + q^6$.

The formula for $R$ is the FORMULA line of the entry, read as in its Maple program. The
polynomial $R(n, q)$ is also the expansion of the formal power series
$\sum_{k \ge 0} x^{2nk + n^2} \prod_{j=1}^{k} (1 - x^{2j-1})$ in $q$. The entry's name writes
the exponent as $nk + n^2$, but the data need $2nk + n^2$.

*References:*
- [A340882](https://oeis.org/A340882), Peter Bala, 2021.
-/

@[expose] public section

namespace OeisA340882

open Finset

/-- The row polynomial $R(n, q) = \sum_{k=0}^{n-1} x^{k^2} \prod_{j=k+1}^{n-1} (x^{2j} - 1)$
with $x = 1 + q$, evaluated at an integer $q$. The table starts at $n = 1$; the value at
$n = 0$ is the empty sum $0$. -/
def a (n : ℕ) (q : ℤ) : ℤ :=
  ∑ k ∈ range n, (1 + q) ^ (k ^ 2) * ∏ j ∈ Ico (k + 1) n, ((1 + q) ^ (2 * j) - 1)

@[category test, AMS 11]
theorem a_1 (q : ℤ) : a 1 q = 1 := by
  simp [a]

@[category test, AMS 11]
theorem a_2 (q : ℤ) : a 2 q = 1 + 3 * q + q ^ 2 := by
  simp [a, sum_range_succ, prod_Ico_eq_prod_range]
  ring

@[category test, AMS 11]
theorem a_3 (q : ℤ) :
    a 3 q = 1 + 8 * q + 24 * q ^ 2 + 30 * q ^ 3 + 20 * q ^ 4 + 7 * q ^ 5 + q ^ 6 := by
  simp [a, sum_range_succ, prod_Ico_eq_prod_range, prod_range_succ]
  ring

@[category test, AMS 11]
theorem a_4 (q : ℤ) :
    a 4 q = 1 + 15 * q + 99 * q ^ 2 + 368 * q ^ 3 + 841 * q ^ 4 + 1302 * q ^ 5 +
      1435 * q ^ 6 + 1149 * q ^ 7 + 668 * q ^ 8 + 276 * q ^ 9 + 77 * q ^ 10 + 13 * q ^ 11 +
      q ^ 12 := by
  simp [a, sum_range_succ, prod_Ico_eq_prod_range, prod_range_succ]
  ring

@[category test, AMS 11]
theorem a_5 (q : ℤ) :
    a 5 q = 1 + 24 * q + 268 * q ^ 2 + 1828 * q ^ 3 + 8446 * q ^ 4 + 28050 * q ^ 5 +
      70378 * q ^ 6 + 138204 * q ^ 7 + 217525 * q ^ 8 + 278663 * q ^ 9 + 293217 * q ^ 10 +
      254462 * q ^ 11 + 182077 * q ^ 12 + 106926 * q ^ 13 + 51053 * q ^ 14 + 19515 * q ^ 15 +
      5831 * q ^ 16 + 1312 * q ^ 17 + 209 * q ^ 18 + 21 * q ^ 19 + q ^ 20 := by
  simp [a, sum_range_succ, prod_Ico_eq_prod_range, prod_range_succ]
  ring

/-- The pre-period of $R(\cdot, q)$ modulo $p^e$ for a prime $p$ with $v = v_p(1 + q) \ge 1$:
$0$ if $e \le v$, $1$ if $v < e \le 5v$, and $\lfloor (e-1)/(2v) \rfloor$ if $e > 5v$. -/
def localPrePeriod (e v : ℕ) : ℕ :=
  if e ≤ v then 0 else if e ≤ 5 * v then 1 else (e - 1) / (2 * v)

/-- The pre-period $P(q, N)$ of $R(\cdot, q)$ modulo $N$: the maximum of `localPrePeriod` over
the primes $p \mid N$ with $p \mid 1 + q$. It is $0$ when $1 + q = 0$, since
$R(n, -1) = (-1)^{n-1}$. -/
def prePeriod (q : ℤ) (N : ℕ) : ℕ :=
  if 1 + q = 0 then 0 else
    (N.primeFactors.filter (fun p : ℕ => (p : ℤ) ∣ 1 + q)).sup
      (fun p => localPrePeriod (N.factorization p) (padicValInt p (1 + q)))

/--
"Conjecture: For fixed integers q and N, the sequence mod(R(n,q),N)n>=1 is either purely
periodic or periodic with a pre-period 1."
- Peter Bala, Feb 21 2021.

The modulus is $N \ge 1$. A purely periodic sequence is also periodic from $n = 2$. So the
conjecture says that some $L \ge 1$ has $R(n + L, q) \equiv R(n, q) \pmod N$ for every
$n \ge 2$. The conjecture is false. For example, it fails for $q = 1$ and $N = 64$.

Disproved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-17-000003"]
theorem conjecture :
    ¬ ∀ (q : ℤ) (N : ℕ), 1 ≤ N →
      ∃ L ≥ 1, ∀ n ≥ 2, a (n + L) q ≡ a n q [ZMOD N] := by
  sorry

/--
Bala's conjecture holds for a given $q$ and every modulus $N \ge 1$ if and only if
$q \in \{-2, -1, 0\}$, that is, $1 + q \in \{-1, 0, 1\}$.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-17-000003"]
theorem conjecture_iff (q : ℤ) :
    (∀ N : ℕ, 1 ≤ N → ∃ L ≥ 1, ∀ n ≥ 2, a (n + L) q ≡ a n q [ZMOD N]) ↔
      q = -2 ∨ q = -1 ∨ q = 0 := by
  sorry

/--
For $q \ne -1$ and every prime $p \mid 1 + q$, Bala's conjecture fails at the modulus
$N = p^{5 v_p(1 + q) + 1}$. The hypothesis $p \mid 1 + q$ excludes $1 + q = \pm 1$.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-17-000003"]
theorem conjecture_fails (q : ℤ) (hq : q ≠ -1) (p : ℕ) (hp : p.Prime)
    (hpq : (p : ℤ) ∣ 1 + q) :
    ¬ ∃ L ≥ 1, ∀ n ≥ 2,
      a (n + L) q ≡ a n q [ZMOD p ^ (5 * padicValInt p (1 + q) + 1)] := by
  sorry

/--
The exact pre-period of $R(n, q)$ modulo $N \ge 1$: for every $n_0$, some $L \ge 1$ has
$R(n + L, q) \equiv R(n, q) \pmod N$ for every $n > n_0$ if and only if $P(q, N) \le n_0$.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-17-000003"]
theorem prePeriod_spec (q : ℤ) (N : ℕ) (hN : 1 ≤ N) (n₀ : ℕ) :
    (∃ L ≥ 1, ∀ n > n₀, a (n + L) q ≡ a n q [ZMOD N]) ↔ prePeriod q N ≤ n₀ := by
  sorry

/--
The corrected conjecture: Bala's conjecture holds for $q$ and $N \ge 1$ if and only if
$1 + q = 0$ or $v_p(N) \le 5 v_p(1 + q)$ for every prime $p$ that divides both $N$ and $1 + q$.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-17-000003"]
theorem conjecture_iff_local (q : ℤ) (N : ℕ) (hN : 1 ≤ N) :
    (∃ L ≥ 1, ∀ n ≥ 2, a (n + L) q ≡ a n q [ZMOD N]) ↔
      1 + q = 0 ∨ ∀ p ∈ N.primeFactors, (p : ℤ) ∣ 1 + q →
        N.factorization p ≤ 5 * padicValInt p (1 + q) := by
  sorry

end OeisA340882

end
