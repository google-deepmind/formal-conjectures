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
# Ultimate Positivity of an Order-6 Gaussian-Pythagorean Linear Recurrence

Decidability of *Positivity* ($\forall n,\, u_n \ge 0$) and *Ultimate Positivity*
($\exists N,\, \forall n \ge N,\, u_n \ge 0$) for integer linear recurrence sequences is known up to
order $5$ and remains open in general at order $6$, where decidability across order-$6$ recurrences
relates to Diophantine approximation and Lagrange spectra of transcendental numbers [OW14].

Consider the minimal order-$6$ integer linear recurrence $(u_n)_{n \ge 0}$ with characteristic
polynomial $P(X) = (X - 25)^2 (X^2 + 14X + 625)^2$, defined for $n \ge 0$ by
$$u_{n+6} = 22 u_{n+5} - 671 u_{n+4} + 37300 u_{n+3} - 419375 u_{n+2} + 8593750 u_{n+1} - 244140625 u_n$$
with initial values $(u_0, u_1, u_2, u_3, u_4, u_5) = (0, 824, 57264, 280104, 22933344, 2428840984)$.
With $\gamma = -7 + 24i = (3 + 4i)^2$ ($|\gamma| = 25$) and normalized rotation angle
$\alpha = \frac{1}{4} + \frac{\arctan(1/7)}{\pi} \in (\frac{1}{4}, \frac{1}{2})$, its closed form is
$$u_n = 25 n \bigl(25^n - \operatorname{Re}(\gamma^n)\bigr) + \operatorname{Im}(\gamma^n)
  = 25^n \Bigl(25 n \bigl(1 - \cos(2\pi n \alpha)\bigr) + \sin(2\pi n \alpha)\Bigr).$$

Although $u_0 = 0$ and $u_n > 0$ for all $1 \le n < q_{149}$ across $9.277 \times 10^{68}$ steps,
universal nonnegativity fails at the $69$-digit $149$-th continued-fraction convergent denominator
$q_{149}$ of $\alpha$ (where $a_{150} = 99 > 25\pi$). Whether $u_n \ge 0$ holds for all sufficiently
large $n$ is open and is equivalent to the finiteness of coprime approximations $(p, q)$ with
$0 < p - q\alpha < \frac{1}{\pi}\arctan(1 / (25 q))$ [Wi26].

*References:*
- [OW14] J. Ouaknine and J. Worrell,
  [Positivity problems for low-order linear recurrence sequences](https://doi.org/10.1137/1.9781611973402.27),
  *Proceedings of the Twenty-Fifth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA)*,
  pp. 366–379, 2014.
- [Wi26] T. Wildberger,
  [skolem-spec-bridge: Six-checker 69-digit minimality certificate, exact arctan threshold equivalence, and critical positivity master classification](https://github.com/TWildberger/skolem-spec-bridge/tree/178b083f386047133ec2a094373cc069c3bf68ac),
  2026.
- [Palomar proof](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000092)
-/

@[expose] public section

namespace Order6SkolemPositivity

open Filter

/-- One shift-register step $u_{n+k} = \sum_{i=0}^{k-1} a_i u_{n+i}$ of an integer linear
recurrence with coefficient list $a = [a_0, \dots, a_{k-1}]$ and state window $w$. -/
def recurrenceStep (a w : List ℤ) : List ℤ :=
  w.tail ++ [(List.zipWith (· * ·) a w).sum]

/-- The $n$-th term of the integer linear recurrence with coefficients $a$ and initial state
window $\mathrm{init}$. -/
def listRecurrence (a init : List ℤ) (n : ℕ) : ℤ :=
  ((recurrenceStep a)^[n] init).headD 0

/-- Recurrence coefficients $[a_0, \dots, a_5]$ for characteristic polynomial
$P(X) = (X - 25)^2 (X^2 + 14X + 625)^2$. -/
def order6Coeffs : List ℤ :=
  [-244140625, 8593750, -419375, 37300, -671, 22]

/-- Initial values $[u_0, \dots, u_5]$ of the unit-kick ($B_0 = 1$) order-$6$ sequence
$u_n = 25 n (25^n - \operatorname{Re}((-7 + 24i)^n)) + \operatorname{Im}((-7 + 24i)^n)$. -/
def order6UnitKickInit : List ℤ :=
  [0, 824, 57264, 280104, 22933344, 2428840984]

/-- The order-$6$ Gaussian-Pythagorean unit-kick integer linear recurrence sequence $(u_n)_{n \ge 0}$. -/
def order6UnitKickSeq (n : ℕ) : ℤ :=
  listRecurrence order6Coeffs order6UnitKickInit n

/-- Sanity check verifying the initial window and the first two recurrence-generated terms
$u_6 = 31560267024$ and $u_7 = 93459315464$, guarding coefficient order and signs. -/
@[category test, AMS 11]
theorem order6UnitKickSeq_prefix :
    (List.range 8).map order6UnitKickSeq =
      [0, 824, 57264, 280104, 22933344, 2428840984, 31560267024, 93459315464] := by
  decide

/-- **Open Question (Ultimate Positivity of `order6UnitKickSeq`):**
Is $u_n \ge 0$ for all sufficiently large $n \in \mathbb{N}$?

Universal nonnegativity fails at the $69$-digit convergent denominator $q_{149}$ of
$\alpha = \frac{1}{4} + \frac{\arctan(1/7)}{\pi}$, and ultimate nonnegativity is equivalent to the
finiteness of $\{(p, q) \in \mathbb{Z} \times \mathbb{N} \mid 1 \le q \land \gcd(p, q) = 1 \land
0 < p - q\alpha < \frac{1}{\pi}\arctan(1 / (25 q))\}$ [Wi26]. -/
@[category research open, question, AMS 11]
theorem order6_unit_kick_ultimate_positivity :
    ∀ᶠ n in atTop, 0 ≤ order6UnitKickSeq n := by
  sorry

/-- **Universal Nonnegativity Fails:**
The sequence `order6UnitKickSeq` is not nonnegative for all $n \in \mathbb{N}$; its least negative
index is the $69$-digit $149$-th continued-fraction convergent denominator $q_{149}$ of
$\alpha = \frac{1}{4} + \frac{\arctan(1/7)}{\pi}$ [Wi26]. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000092"]
theorem not_forall_nonneg_order6_unit_kick :
    ¬ (∀ n : ℕ, 0 ≤ order6UnitKickSeq n) := by
  sorry

end Order6SkolemPositivity
