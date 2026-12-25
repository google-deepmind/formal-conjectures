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
# Erdős Problem 943

*References:*
- [erdosproblems.com/943](https://www.erdosproblems.com/943)
- [Ha26] ahaytoumi97, *Erdős 943: sums of two powerful numbers* (2026), Lean 4 proofs,
  [ahaytoumi97/erdos-943-seven-eighteenths](https://github.com/ahaytoumi97/erdos-943-seven-eighteenths/tree/9d2f1b47),
  `Further943/Challenge.lean`.
- [Hx26] *Sums of two powerful numbers and canonical heights of rational maps* (2026), preprint
  [hexagon:2612.01710v1](https://hexagonmath.org/abs/2612.01710).
- [Vo98] Vojta, Paul, A more general abc conjecture. Internat. Math. Res. Notices 1998, no. 21,
  1103--1116. [arXiv:math/9806171](https://arxiv.org/abs/math/9806171)
-/

@[expose] public section

open AdditiveCombinatorics Nat Filter

namespace Erdos943

/--
Let $A$ be the set of powerful numbers. Is is true that $1_A\ast 1_A(n)=n^{o(1)}$ for every $n$?
-/
@[category research open, question, AMS 11]
theorem erdos_943 :
    ∃ (o : ℕ → ℝ), o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n in atTop, (sumRep {n | Powerful n} n) ≤ (n : ℝ)^(o n) := by
  sorry

/--
For every $\varepsilon > 0$, $1_A\ast 1_A(n) \ll n^{7/18+\varepsilon}$.

There are $\ll n^{1/2}$ powerful numbers up to $n$, so $1_A\ast 1_A(n) \ll n^{1/2}$ trivially.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000064"]
theorem erdos_943.variants.upper_bound_seven_eighteenths :
    ∀ ε > (0 : ℝ), (fun n : ℕ ↦ (sumRep {n | Powerful n} n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((7 : ℝ) / 18 + ε) := by
  sorry

/--
For every $\delta > 0$, infinitely many $n$ satisfy
$$1_A\ast 1_A(n) \ge n^{(\log 2 - \delta) / \log \log n}.$$
So $n^{o(1)}$ in `erdos_943` cannot be replaced by $n^{c / \log \log n}$ with $c < \log 2$.

This is proved in Lean in [Ha26].
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000137"]
theorem erdos_943.variants.frequently_lower_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((Real.log 2 - δ) / Real.log (Real.log n)) ≤ (sumRep {n | Powerful n} n : ℝ) := by
  sorry

/--
For $t \in \mathbb{Q}^k$, write $t_j = x_j / m_j$ in lowest terms with $m_j > 0$. This is the
product of the distinct primes that divide $\prod_j |x_j| (m_j - |x_j|) m_j$. For
$t \in (0, 1)^k$, these are the primes at which some $t_j$ reduces to $0$, $1$ or $\infty$.
-/
noncomputable def contactRad {k : ℕ} (t : Fin k → ℚ) : ℝ :=
  ∏ p ∈ (∏ j, (t j).num.natAbs * ((t j).den - (t j).num.natAbs) * (t j).den).primeFactors,
    (p : ℝ)

/--
A quantitative truncated Vojta inequality on $(\mathbb{P}^1)^k$ for the divisor $D$ of the $3k$
hyperplanes $t_j = 0$, $t_j = 1$ and $t_j = \infty$, at the rational points of $(0, 1)^k$. Here
$k = 8 \ell$. For every $\ell \ge 1$ there is a nonzero $P \in \mathbb{Q}[t_1, \dots, t_k]$, of
degree at most $b(\ell)$ in each variable, such that
$$\Big(1 - \frac{1}{4 \ell}\Big) \sum_j \log m_j
  \le \log \operatorname{rad}\Big(\prod_j x_j (m_j - x_j) m_j\Big) + C(\ell)$$
for every $t \in (0, 1)^k$ with $P(t) \ne 0$, where $t_j = x_j / m_j$ in lowest terms.

For a fixed $\ell$, with no bound on the constant or on $P$, this is a case of
[Vo98, Conjecture 2.3]: the base field is $\mathbb{Q}$, $S = \{\infty\}$, $X = (\mathbb{P}^1)^k$,
$A = \mathcal{O}(1, \dots, 1)$ and $r = 1$. Then $K_X + D = \mathcal{O}(1, \dots, 1)$, so
$h_{K(D)}(t) = \sum_j \log m_j + O(1)$. The truncated counting function $N^{(1)}(D, t)$ counts
each prime once, so it is $\log$ `contactRad t`. [Hx26, (2.1)] states the same inequality.
-/
def TruncatedVojtaWith (C : ℕ → ℝ) (b : ℕ → ℕ) : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → ∃ P : MvPolynomial (Fin (8 * ℓ)) ℚ, P ≠ 0 ∧ (∀ j, P.degreeOf j ≤ b ℓ) ∧
    ∀ t : Fin (8 * ℓ) → ℚ, (∀ j, 0 < t j ∧ t j < 1) → MvPolynomial.eval t P ≠ 0 →
      (1 - 1 / (4 * (ℓ : ℝ))) * ∑ j, Real.log (t j).den ≤ Real.log (contactRad t) + C ℓ

/--
Let $A > 0$. If `TruncatedVojtaWith C b` holds, with $C(\ell) \le e^{A \ell}$ and
$\log b(\ell) \le e^{A \ell}$ for all large $\ell$, then for every $\delta > 0$,
$$1_A\ast 1_A(n) \le n^{(A + \tfrac12 \log 5 + \delta) / \log \log n}$$
for all large $n$.

The growth condition on $C$ and $b$ is an extra assumption of [Ha26]. It is not part of Vojta's
conjecture, and it is not known to hold. [Hx26] gives no rate. This is proved in Lean in [Ha26].
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000137"]
theorem erdos_943.variants.rate_of_truncatedVojtaWith {C : ℕ → ℝ} {b : ℕ → ℕ} {A : ℝ}
    (hA : 0 < A) (h : TruncatedVojtaWith C b)
    (hC : ∀ᶠ ℓ : ℕ in atTop, C ℓ ≤ Real.exp (A * ℓ))
    (hb : ∀ᶠ ℓ : ℕ in atTop, Real.log (b ℓ) ≤ Real.exp (A * ℓ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (sumRep {n | Powerful n} n : ℝ) ≤
      (n : ℝ) ^ ((A + Real.log 5 / 2 + δ) / Real.log (Real.log n)) := by
  sorry

/--
A function grows subexponentially: for every $A > 0$ it is below $e^{A \ell}$ for all large
$\ell$. Equivalently $\log^+ f(\ell) = o(\ell)$. A bound $f(\ell) \le c \ell^d$ gives this, so
any constant polynomial in the number of marks is subexponential.
-/
def IsSubexponential (f : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ᶠ ℓ : ℕ in atTop, f ℓ ≤ Real.exp (A * ℓ)

/--
If `TruncatedVojtaWith C b` holds with $C$ and $\ell \mapsto \log b(\ell)$ both
`IsSubexponential`, then
$$1_A\ast 1_A(n) \le n^{(\tfrac12 \log 5 + o(1)) / \log \log n}.$$

The $A$ of `erdos_943.variants.rate_of_truncatedVojtaWith` is not a cost of the method. There
$A$ is a fixed input, and the proof of [Ha26] takes
$\ell = \lceil \log \log n / (A + \delta / 5) \rceil$. For each target $\delta > 0$ it applies
that theorem with $A = \delta / 2$, and with $\delta / 2$ for the remaining error, giving the
exponent $\tfrac12 \log 5 + \delta$. This is proved in Lean in [Ha26].
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000137"]
theorem erdos_943.variants.rate_of_isSubexponential {C : ℕ → ℝ} {b : ℕ → ℕ}
    (h : TruncatedVojtaWith C b) (hC : IsSubexponential C)
    (hb : IsSubexponential fun ℓ => Real.log (b ℓ)) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
      (sumRep {n | Powerful n} n : ℝ) ≤
        (n : ℝ) ^ ((Real.log 5 / 2 + o n) / Real.log (Real.log n)) := by
  sorry

end Erdos943
