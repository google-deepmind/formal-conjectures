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
# Artin's $p$-adic conjecture

In 1936, Emil Artin conjectured that every $p$-adic field $\mathbb{Q}_p$ is a $C_2$-field: every
homogeneous polynomial $F \in \mathbb{Q}_p[x_0, \dots, x_{n-1}]$ of degree $d \ge 1$ in $n > d^2$
variables has a nontrivial zero in $\mathbb{Q}_p^n$.

Classical results establish Artin's conjecture for $d = 1$ (linear algebra), $d = 2$
(Hasse–Minkowski), and $d = 3$ (Dem'yanov 1950; Lewis 1952), as well as for every fixed degree $d$
and all sufficiently large primes $p \ge p_0(d)$ (Ax–Kochen 1965). In 1966, Terjanian [Te66]
disproved the general conjecture by constructing a homogeneous quartic ($d = 4$) in $18 > 16$
variables over $\mathbb{Q}_2$ with no nontrivial zero.

All known counterexamples due to Terjanian, Arkhipov–Karatsuba, and Lewis–Montgomery occur in even
or composite degrees. Heath-Brown [HB10] highlighted the possibility that Artin's conjecture might
still hold for all prime degrees (also called $\text{Conjecture}^*$ in [BK25]) and noted the
absence of odd-degree counterexamples. For quintics ($d = 5$), Leep–Yeomans (1996) and Dumke
(2017) proved the conjecture for all $p \ge 7$, leaving $p \in \{2, 3, 5\}$ open; in particular,
the case $p = 2, d = 5$ is recorded as `artin_conjecture_padic_quintic_q2`.

*References:*
* [Ar65] Artin, E. (1965). *The Collected Papers of Emil Artin* (ed. S. Lang and J. T. Tate),
  Addison-Wesley, Reading, MA.
* [Te66] Terjanian, G. (1966). "Un contre-exemple à une conjecture d'Artin."
  *C. R. Acad. Sci. Paris Sér. A-B* 262, A612.
* [HB10] Heath-Brown, D. R. (2010). "Zeros of $p$-adic forms."
  *Proceedings of the International Congress of Mathematicians 2010 (ICM 2010)*,
  Vol. II, pp. 249--262. [arXiv:1002.3754](https://arxiv.org/abs/1002.3754)
* [BK25] Beneish, L. and Keyes, C. (2025). "Effective Bertini theorems and Artin's conjecture for
  forms of degree $7$ and $11$." [arXiv:2508.20192](https://arxiv.org/abs/2508.20192)
-/

@[expose] public section

namespace ArtinConjecturePAdic

/--
**Artin's $p$-adic conjecture (1936) — disproved.**

Artin conjectured that for every prime $p$, every degree $d \ge 1$, and every $n > d^2$, every
homogeneous polynomial of degree $d$ in $n$ variables over $\mathbb{Q}_p$ has a nontrivial zero
in $\mathbb{Q}_p^n$. Terjanian [Te66] disproved this conjecture for $p = 2, d = 4, n = 18$.
-/
@[category research solved, AMS 11]
theorem artin_conjecture_padic :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), 1 ≤ d →
      ∀ (n : ℕ), d ^ 2 < n →
      ∀ F : MvPolynomial (Fin n) ℚ_[p], F.IsHomogeneous d →
        ∃ x : Fin n → ℚ_[p], x ≠ 0 ∧ MvPolynomial.eval x F = 0 := by
  sorry

/--
**Artin's $p$-adic conjecture for odd degrees.**

For every prime $p$, every odd degree $d$, and every $n > d^2$, every homogeneous polynomial of
degree $d$ in $n$ variables over $\mathbb{Q}_p$ has a nontrivial zero in $\mathbb{Q}_p^n$.
The cases $d = 1$ and $d = 3$ hold by linear algebra and Dem'yanov–Lewis; see [HB10].
-/
@[category research open, AMS 11]
theorem artin_conjecture_padic_odd_degree :
    ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), Odd d →
      ∀ (n : ℕ), d ^ 2 < n →
      ∀ F : MvPolynomial (Fin n) ℚ_[p], F.IsHomogeneous d →
        ∃ x : Fin n → ℚ_[p], x ≠ 0 ∧ MvPolynomial.eval x F = 0 := by
  sorry

/--
**Artin's $p$-adic conjecture for prime degrees.**

For every prime $p$, every prime degree $d$, and every $n > d^2$, every homogeneous polynomial of
degree $d$ in $n$ variables over $\mathbb{Q}_p$ has a nontrivial zero in $\mathbb{Q}_p^n$.
The cases $d = 2$ and $d = 3$ hold by Hasse–Minkowski and Dem'yanov–Lewis; this is highlighted in
[HB10] and called $\text{Conjecture}^*$ in [BK25].
-/
@[category research open, AMS 11]
theorem artin_conjecture_padic_prime_degree :
    ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), d.Prime →
      ∀ (n : ℕ), d ^ 2 < n →
      ∀ F : MvPolynomial (Fin n) ℚ_[p], F.IsHomogeneous d →
        ∃ x : Fin n → ℚ_[p], x ≠ 0 ∧ MvPolynomial.eval x F = 0 := by
  sorry

/--
**Artin's $2$-adic conjecture for quintics ($p = 2, d = 5$).**

Every homogeneous polynomial of degree $5$ in $n > 25$ variables over $\mathbb{Q}_2$ has a
nontrivial zero in $\mathbb{Q}_2^n$. This is the smallest open prime-degree case after
Leep–Yeomans (1996) and Dumke (2017) established $d = 5$ for all $p \ge 7$.
-/
@[category research open, AMS 11]
theorem artin_conjecture_padic_quintic_q2 :
    ∀ (n : ℕ), 25 < n →
      ∀ F : MvPolynomial (Fin n) ℚ_[2], F.IsHomogeneous 5 →
        ∃ x : Fin n → ℚ_[2], x ≠ 0 ∧ MvPolynomial.eval x F = 0 := by
  sorry

end ArtinConjecturePAdic
