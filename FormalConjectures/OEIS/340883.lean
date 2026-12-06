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
# Row sums of A340882

For $n \ge 1$ the sequence is
$$a(n) = \sum_{k=0}^{n-1} 2^{k^2} \prod_{j=k+1}^{n-1} \left(2^{2j} - 1\right).$$
It lists the row sums $R(n, 1)$ of the table A340882 of the polynomials
$R(n, q) = \sum_{k=0}^{n-1} x^{k^2} \prod_{j=k+1}^{n-1} (x^{2j} - 1)$ with $x = 1 + q$.
It begins $1, 5, 91, 6245, 1658011, \dots$.

*References:*
- [A340883](https://oeis.org/A340883), Peter Bala, 2021.
- [A340882](https://oeis.org/A340882), Peter Bala, 2021.
-/

@[expose] public section

namespace OeisA340883

open Finset

/-- $a(n) = \sum_{k=0}^{n-1} 2^{k^2} \prod_{j=k+1}^{n-1} (2^{2j} - 1)$. The sequence starts at
$n = 1$; the value at $n = 0$ is the empty sum $0$. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ range n, 2 ^ (k ^ 2) * ∏ j ∈ Ico (k + 1) n, (2 ^ (2 * j) - 1)

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  decide

@[category test, AMS 11]
theorem a_2 : a 2 = 5 := by
  decide

@[category test, AMS 11]
theorem a_3 : a 3 = 91 := by
  decide

@[category test, AMS 11]
theorem a_4 : a 4 = 6245 := by
  decide

@[category test, AMS 11]
theorem a_5 : a 5 = 1658011 := by
  decide

/-- The pre-period of the A340882 polynomials $R(\cdot, q)$ modulo $p^e$ for a prime $p$ with
$v = v_p(1 + q) \ge 1$: $0$ if $e \le v$, $1$ if $v < e \le 5v$, and
$\lfloor (e-1)/(2v) \rfloor$ if $e > 5v$. -/
def localPrePeriod (e v : ℕ) : ℕ :=
  if e ≤ v then 0 else if e ≤ 5 * v then 1 else (e - 1) / (2 * v)

/-- The pre-period $P(q, N)$ of the A340882 polynomials $R(\cdot, q)$ modulo $N$: the maximum
of `localPrePeriod` over the primes $p \mid N$ with $p \mid 1 + q$, and $0$ when $1 + q = 0$.
Since $a = R(\cdot, 1)$, $P(1, m)$ is the pre-period of $a$ modulo $m$. -/
def prePeriod (q : ℤ) (N : ℕ) : ℕ :=
  if 1 + q = 0 then 0 else
    (N.primeFactors.filter (fun p : ℕ => (p : ℤ) ∣ 1 + q)).sup
      (fun p => localPrePeriod (N.factorization p) (padicValInt p (1 + q)))

/--
"1) The sequence taken modulo n becomes periodic with a pre-period of length either 0 or 1, and
with the minimum period dividing phi(n). For example, taken modulo 21 the sequence becomes
[1, 5, 7, 8, 19, 14, 1, 5, 7, 8, 19, 14, ...], apparently a purely periodic sequence of
period 6."
- Peter Bala, Feb 16 2021.

Bala's $n$ is the modulus; here it is $m \ge 1$. The conjecture says that some $L \ge 1$ with
$L \mid \varphi(m)$ has $a(n + L) \equiv a(n) \pmod m$ for every $n \ge 2$. This form is exact:
every eventual period is a multiple of the least one, and the start of periodicity does not
depend on the chosen period. The conjecture is false for $m = 64$; see `a_mod_64`.

Disproved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-17-000003"]
theorem conjecture_1 :
    ¬ ∀ m : ℕ, 1 ≤ m →
      ∃ L ≥ 1, L ∣ m.totient ∧ ∀ n ≥ 2, a (n + L) ≡ a n [ZMOD m] := by
  sorry

/--
Modulo $64$: $a(2) = 5$, and for $n \ge 1$, $a(2n + 1) \equiv 27$ and
$a(2n + 2) \equiv 37 \pmod{64}$. So the value $a(2)$ never recurs, and the pre-period modulo
$64$ is $2$.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-17-000003"]
theorem a_mod_64 :
    a 2 = 5 ∧ ∀ n ≥ 1, a (2 * n + 1) ≡ 27 [ZMOD 64] ∧ a (2 * n + 2) ≡ 37 [ZMOD 64] := by
  sorry

/--
The pre-period part of conjecture 1), corrected: for $m \ge 1$, some $L \ge 1$ has
$a(n + L) \equiv a(n) \pmod m$ for every $n \ge 2$ if and only if $64 \nmid m$.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-17-000003"]
theorem conjecture_1_prePeriod_iff (m : ℕ) (hm : 1 ≤ m) :
    (∃ L ≥ 1, ∀ n ≥ 2, a (n + L) ≡ a n [ZMOD m]) ↔ ¬ 64 ∣ m := by
  sorry

/--
The period part of conjecture 1) holds for every $m \ge 1$: $a(n + \varphi(m)) \equiv a(n)
\pmod m$ for every $n > P(1, m)$.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-17-000003"]
theorem a_period_totient (m : ℕ) (hm : 1 ≤ m) :
    ∀ n > prePeriod 1 m, a (n + m.totient) ≡ a n [ZMOD m] := by
  sorry

/--
The corrected conjecture 1): it holds for the modulus $m \ge 1$ if and only if $64 \nmid m$.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-17-000003"]
theorem conjecture_1_iff (m : ℕ) (hm : 1 ≤ m) :
    (∃ L ≥ 1, L ∣ m.totient ∧ ∀ n ≥ 2, a (n + L) ≡ a n [ZMOD m]) ↔ ¬ 64 ∣ m := by
  sorry

/-- The period of $a$ modulo $m$: the least $L \ge 1$ with $a(n + L) \equiv a(n) \pmod m$ for
all large $n$. -/
noncomputable def period (m : ℕ) : ℕ :=
  sInf {L : ℕ | 1 ≤ L ∧ ∃ n₀, ∀ n > n₀, a (n + L) ≡ a n [ZMOD m]}

/--
"2) If n and m are coprime then the period of the sequence taken modulo n*m equals the l.c.m.
of the periods of the sequence taken modulo n and taken modulo m."
- Peter Bala, Feb 16 2021.

The period modulo $m$ is the least eventual period. If $m_1 m_2 = 0$, coprimality makes the
other modulus $1$, and the identity holds trivially.

Proved by Wentao Li, with AI assistance. The proof is the Chinese remainder theorem for
sequences that are eventually periodic modulo every modulus.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-17-000003"]
theorem conjecture_2 (m₁ m₂ : ℕ) (h : m₁.Coprime m₂) :
    period (m₁ * m₂) = (period m₁).lcm (period m₂) := by
  sorry

end OeisA340883

end
