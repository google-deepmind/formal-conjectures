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
# BCC primes and pseudo-real Riemann surfaces

Bujalance, Cirre and Conder study the maximum order of an abelian group of automorphisms of a
pseudo-real Riemann surface. Their extremal genera have the form $g = p + 1$, where `p` is a
*BCC prime*: a prime `p` such that every prime factor `q` of $p + 2$ satisfies
$q \equiv -1 \pmod{4}$. The first BCC primes are
$5, 7, 17, 19, 29, 31, 41, 47, 61, 67, 79, 97, 101, 127, 131, 137$.

It is not known whether there are infinitely many BCC primes. Iwaniec's theorem gives infinitely
many primes `p` such that every prime factor of $p + 2$ is $\equiv 1 \pmod{4}$, but the case $-1$ is
open. A Hardy–Littlewood style heuristic gives an asymptotic count with the explicit constant
$c'$ of equation (29), which is numerically about $0.8981$.

*Reference:* [A number-theoretic problem concerning pseudo-real Riemann surfaces](https://arxiv.org/abs/2401.00270)

**A number-theoretic problem concerning pseudo-real Riemann surfaces**
by *Gareth A. Jones, Alexander K. Zvonkin*
-/

@[expose] public section

open Asymptotics Filter

namespace Arxiv.«2401.00270»

/-- A *BCC prime* is a prime `p` such that every prime factor `q` of $p + 2$ satisfies
$q \equiv -1 \pmod{4}$. -/
def IsBCCPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∀ q ∈ (p + 2).primeFactors, q % 4 = 3

/-- **Conjecture 1.3** (Bujalance, Cirre, Conder): there are infinitely many BCC primes. -/
@[category research open, AMS 11]
theorem infinite_bcc_primes : {p : ℕ | IsBCCPrime p}.Infinite := by
  sorry

/-- The Mertens-type constant $C(4, 1)$ of Languasco and Zaccagnini, equation (10) of the paper:
$\prod_{q \le x, q \equiv 1 (4)} (1 - 1 / q) \sim C(4, 1) / \sqrt{\ln x}$ as $x \to \infty$, with
the product over primes. -/
noncomputable def mertensC41 : ℝ :=
  limUnder atTop fun x : ℕ =>
    Real.sqrt (Real.log x) * ∏ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % 4 = 1),
      (1 - 1 / (q : ℝ))

/-- The constant $c'$ of equation (29) of the paper:
$c' = \prod_{q \equiv 1 (4)} (1 - 1 / (q - 1)^2) \cdot \sqrt{e^\gamma / \pi} \cdot C(4, 1)$, where
$\gamma$ is the Euler–Mascheroni constant and the product is over primes $q \equiv 1 \pmod{4}$.
Section 7 of the paper gives the approximation $c' \approx 0.8981$. -/
noncomputable def bccConstant : ℝ :=
  (∏' q : {q : ℕ // q.Prime ∧ q % 4 = 1}, (1 - 1 / ((q : ℝ) - 1) ^ 2)) *
    Real.sqrt (Real.exp Real.eulerMascheroniConstant / Real.pi) * mertensC41

/-- **Conjecture 6.1** (Jones, Zvonkin): the number of BCC primes $p \le x$ is asymptotic to
$c' \int_2^x dt / (\ln t)^{3/2}$, where $c'$ is the constant `bccConstant` of equation (29). -/
@[category research open, AMS 11]
theorem bcc_primes_asymptotic :
    (fun x : ℕ => ({p : ℕ | p ≤ x ∧ IsBCCPrime p}.ncard : ℝ)) ~[atTop]
      fun x : ℕ => bccConstant * ∫ t in (2 : ℝ)..x, Real.log t ^ (-(3 / 2 : ℝ)) := by
  sorry

end Arxiv.«2401.00270»
