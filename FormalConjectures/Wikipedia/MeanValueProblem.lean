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
# Mean value problem

*Reference:*
- [Wikipedia](https://en.wikipedia.org/wiki/Mean_value_problem)
- [The fundamental theorem of algebra and complexity theory](https://www.ams.org/journals/bull/1981-04-01/S0273-0979-1981-14858-8/)
by Steve Smale

Given a complex polynomial $p$ of degree $d ≥ 2$ and a complex number $z$
there is a critical point $c$ of $p$, such that $|p(z)-p(c)|/|z-c| ≤ K* |p'(z)|$ for $K=1$.


The conjecture has been proven for:
* `K = 4`
  [The fundamental theorem of algebra and complexity theory](https://www.ams.org/journals/bull/1981-04-01/S0273-0979-1981-14858-8/)
  by *Steve Smale*
* `K = (d-1)/d` at a point $z$ if the normalised polynomial $p(X + z) - p(z)$ has only real
  roots, or if all its nonzero roots have the same norm.
  [Critical points and values of complex polynomials](https://doi.org/10.1016/0885-064X(89)90019-8)
  by *David Tischler*

The conjecture is false, and `K = 4` is the best constant:
* `K = 1` fails:
  [Smale's mean value conjecture (K = 1): disproof](https://github.com/tadamcz/mean-value-problem)
  by *Tom Adamczewski*, a Lean proof found by GPT-6 Astra; see also
  [From boundary geometry to counterexamples in Smale's mean value problem](https://arxiv.org/abs/2610.36158)
  by *Tom Adamczewski and Matthew J. Colbrook*, and
  [Smale's mean value constant and admissible univalent Blaschke pairs](https://arxiv.org/abs/2610.21472)
  by *Aneesh Jatar and Tuen Wai Ng*, who show that every `K ≤ 1.1018` fails.
* every `K < 4` fails:
  [Smale's mean value constant (1981) equals 4](https://arxiv.org/abs/2611.17373)
  by *Dave Goel*
-/

@[expose] public section

namespace MeanValueProblem

/--
Given a complex polynomial $p$ of degree $d ≥ 2$ and a complex number $z$
there is a critical point $c$ of $p$, such that $|p(z)-p(c)|/|z-c| ≤ |p'(z)|$.

This is false (Adamczewski, with a Lean proof); it also follows from
`mean_value_problem_leq_4_sharp`.
-/
@[category research solved, AMS 12, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-12-000015&version=1"]
lemma mean_value_problem : ¬ ∀ p : Polynomial ℂ, 2 ≤ p.degree → ∀ z : ℂ,
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ ‖p.derivative.eval z‖ := by
  sorry

/--
The following weaker version of the mean value problem has been proven.
Given a complex polynomial $p$ of degree $d ≥ 2$ and a complex number $z$
there a critical point $c$ of $p$, such that $|p(z)-p(c)|/|z-c| ≤ 4|p'(z)|$.
-/
@[category research solved, AMS 12]
lemma mean_value_problem_leq_4 (p : Polynomial ℂ) (hp : 2 ≤ p.degree) (z : ℂ) :
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ 4 *‖p.derivative.eval z‖ := by
  sorry

/--
The constant $4$ in `mean_value_problem_leq_4` is best possible: for every $K < 4$ there are a
complex polynomial $p$ of degree $d ≥ 2$ and a complex number $z$ such that
$|p(z)-p(c)|/|z-c| > K |p'(z)|$ for every critical point $c$ of $p$.
-/
@[category research solved, AMS 12, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-12-000015&version=1"]
lemma mean_value_problem_leq_4_sharp (K : ℝ) (hK : K < 4) :
    ¬ ∀ p : Polynomial ℂ, 2 ≤ p.degree → ∀ z : ℂ,
      ∃ c : ℂ, p.derivative.eval c = 0 ∧
        ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ K * ‖p.derivative.eval z‖ := by
  sorry

/--
The following tighter bound depending on the degree $d$ of the polynomial $p$ has been shown by
Tischler. Let $z$ be a complex number such that the normalised polynomial $p(X + z) - p(z)$ has
only real roots, i.e. every $x$ with $p(x) = p(z)$ satisfies
$\operatorname{Im} x = \operatorname{Im} z$. Then there is a critical point $c$ of $p$ such that
$|p(z)-p(c)|/|z-c| \le (d-1)/d \cdot |p'(z)|$.
-/

@[category research solved, AMS 12, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-30-000024"]
lemma mean_value_problem_of_real_roots (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) (z : ℂ)
    (h : ∀ x : ℂ, p.eval x = p.eval z → x.im = z.im) :
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ (p.natDegree - 1)/ p.natDegree * ‖p.derivative.eval z‖ := by
  sorry

/--
The following tighter bound depending on the degree $d$ of the polynomial $p$ has been shown by
Tischler. Let $z$ be a complex number such that all nonzero roots of the normalised polynomial
$p(X + z) - p(z)$ have the same norm, i.e. all $x \ne z$ with $p(x) = p(z)$ have the same
distance to $z$. Then there is a critical point $c$ of $p$ such that
$|p(z) - p(c)|/|z-c| \le (d-1)/d \cdot |p'(z)|$.
-/

@[category research solved, AMS 12, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-30-000024"]
lemma mean_value_problem_of_roots_same_norm (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) (z : ℂ)
    (h : ∀ x y : ℂ, p.eval x = p.eval z → p.eval y = p.eval z → x ≠ z → y ≠ z →
      ‖x - z‖ = ‖y - z‖) :
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ (p.natDegree - 1)/ p.natDegree * ‖p.derivative.eval z‖ := by
  sorry

end MeanValueProblem
