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
# Artin's $p$-adic conjecture for odd and prime degrees $d \ge 7$

In 1936, Emil Artin conjectured that every $p$-adic field $\mathbb{Q}_p$ is a $C_2$-field: every
homogeneous polynomial $F \in \mathbb{Q}_p[x_0, \dots, x_{n-1}]$ of degree $d \ge 1$ in $n > d^2$
variables has a nontrivial zero in $\mathbb{Q}_p^n$.

Classical results establish Artin's conjecture for $d = 1$ (linear algebra), $d = 2$
(Hasse–Minkowski), and $d = 3$ (Dem'yanov 1950; Lewis 1952), as well as for every fixed degree $d$
and all sufficiently large primes $p \ge p_0(d)$ (Ax–Kochen 1965). In 1966, Terjanian [Te66]
disproved the general conjecture by constructing a homogeneous quartic ($d = 4$) in $18 > 16$
variables over $\mathbb{Q}_2$ with no nontrivial zero.

For quintics ($d = 5$), Leep and Yeomans established the conjecture for residue-field size at least
$47$, Dumke improved this to residue-field size greater than $9$, and Beneish and Keyes [BK25, §1.2]
supplied the bound $p > 5$. A December 2026 Palomar entry
([PALOMAR-2026-12-04-000070](https://delphi.science/r/palomar/PALOMAR-2026-12-04-000070)) reports an
explicit integral homogeneous quintic ($d = 5$) in $27 > 25$ variables with only the trivial zero
over $\mathbb{Q}_2$, refuting the unrestricted odd-degree and prime-degree conjectures at $d = 5$.

The declarations below record the remaining open $\mathbb{Q}_p$ questions for odd degrees $d \ge 7$
and prime degrees $d \ge 7$ (see Heath-Brown [HB10] and the more general prime-degree conjecture
over all finite extensions $K / \mathbb{Q}_p$ in Beneish–Keyes [BK25, §1.2]).

*References:*
* [Ar65] Artin, E. (1965). *The Collected Papers of Emil Artin* (ed. S. Lang and J. T. Tate),
  Addison-Wesley, Reading, MA.
* [Te66] Terjanian, G. (1966). "Un contre-exemple à une conjecture d'Artin."
  *C. R. Acad. Sci. Paris Sér. A-B* 262, A612.
* [HB10] Heath-Brown, D. R. (2010). "Zeros of $p$-adic forms."
  *Proceedings of the International Congress of Mathematicians 2010 (ICM 2010)*,
  Vol. II, pp. 249--262. [arXiv:1002.3754](https://arxiv.org/abs/1002.3754)
* [BK25] Beneish, L. and Keyes, C. (2025). "Effective Bertini theorems and zeros of $p$-adic forms
  of degrees $7$ and $11$." [arXiv:2508.20192](https://arxiv.org/abs/2508.20192)
-/

@[expose] public section

namespace ArtinConjecturePAdic

/--
**Artin's $p$-adic conjecture for odd degrees $d \ge 7$.**

Does every homogeneous polynomial of odd degree $d \ge 7$ in $n > d^2$ variables over
$\mathbb{Q}_p$ (for every prime $p$) have a nontrivial zero in $\mathbb{Q}_p^n$? The cases $d = 1$
and $d = 3$ hold by linear algebra and Dem'yanov–Lewis; for $d = 5$, a $27$-variable counterexample
over $\mathbb{Q}_2$ is reported in
[PALOMAR-2026-12-04-000070](https://delphi.science/r/palomar/PALOMAR-2026-12-04-000070).
-/
@[category research open, question, AMS 11]
theorem artin_conjecture_padic_odd_degree_ge_seven :
    ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), 7 ≤ d → Odd d →
      ∀ (n : ℕ), d ^ 2 < n →
      ∀ F : MvPolynomial (Fin n) ℚ_[p], F.IsHomogeneous d →
        ∃ x : Fin n → ℚ_[p], x ≠ 0 ∧ MvPolynomial.eval x F = 0 := by
  sorry

/--
**Artin's $p$-adic conjecture for prime degrees $d \ge 7$ over $\mathbb{Q}_p$.**

Does every homogeneous polynomial of prime degree $d \ge 7$ in $n > d^2$ variables over
$\mathbb{Q}_p$ (for every prime $p$) have a nontrivial zero in $\mathbb{Q}_p^n$? This is the
$\mathbb{Q}_p$ special case (for $d \ge 7$) of the prime-degree conjecture in Beneish–Keyes
[BK25, §1.2], which ranges over all finite extensions of $\mathbb{Q}_p$ (see also [HB10]). The
cases $d = 2$ and $d = 3$ hold by Hasse–Minkowski and Dem'yanov–Lewis; for $d = 5$, a $27$-variable
counterexample over $\mathbb{Q}_2$ is reported in
[PALOMAR-2026-12-04-000070](https://delphi.science/r/palomar/PALOMAR-2026-12-04-000070).
-/
@[category research open, question, AMS 11]
theorem artin_conjecture_padic_prime_degree_ge_seven :
    ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), 7 ≤ d → d.Prime →
      ∀ (n : ℕ), d ^ 2 < n →
      ∀ F : MvPolynomial (Fin n) ℚ_[p], F.IsHomogeneous d →
        ∃ x : Fin n → ℚ_[p], x ≠ 0 ∧ MvPolynomial.eval x F = 0 := by
  sorry

end ArtinConjecturePAdic
