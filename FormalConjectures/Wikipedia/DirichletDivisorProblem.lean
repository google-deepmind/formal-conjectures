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
# Dirichlet divisor problem

Let $d(n)$ be the number of divisors of $n$ and $D(x) = \sum_{n \le x} d(n)$ the divisor
summatory function. Dirichlet's hyperbola method gives
$$D(x) = x \log x + (2\gamma - 1) x + \Delta(x), \qquad \Delta(x) = O(x^{1/2}),$$
where $\gamma$ is the Euler–Mascheroni constant. The **Dirichlet divisor problem** asks for the
infimum $\theta$ of exponents with $\Delta(x) = O(x^{\theta})$. It is conjectured that
$\theta = 1/4$, i.e. $\Delta(x) = O(x^{1/4 + \varepsilon})$ for every $\varepsilon > 0$. Hardy
showed $\theta \ge 1/4$, so the conjecture would be sharp. Huxley's bound
$\theta \le 131/416 \approx 0.3149$ [Hu03] is now historical: the best known upper bound is
$\theta \le 0.314483\ldots$, due to Li and Yang [LY23]. The problem remains open.

*References:*
- [Wikipedia: Divisor summatory function](https://en.wikipedia.org/wiki/Divisor_summatory_function)
- [Wikipedia: Dirichlet divisor problem](https://en.wikipedia.org/wiki/Divisor_summatory_function#Dirichlet's_divisor_problem)
- [Di49] P. G. L. Dirichlet, *Über die Bestimmung der mittleren Werthe in der Zahlentheorie*,
  Abhandl. Königl. Preuss. Akad. Wiss. (1849), 69-83.
- [Ha16] G. H. Hardy, *On Dirichlet's divisor problem*, Proc. London Math. Soc. (1916), 1-25.
- [Hu03] M. N. Huxley, *Exponential sums and lattice points III*, Proc. London Math. Soc.
  (2003), 591-609.
- [LY23] X. Li, X. Yang, *An improvement on Gauss's circle problem and Dirichlet's divisor
  problem*, [arXiv:2308.14859](https://arxiv.org/abs/2308.14859) (2023), Theorem 1.2.
-/

@[expose] public section

open Filter Asymptotics Real

namespace DirichletDivisorProblem

/-- The divisor summatory function $D(x) = \sum_{n \le x} d(n)$, where $d(n)$ is the number of
divisors of $n$. -/
noncomputable def divisorSummatory (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)

/-- The error term $\Delta(x) = D(x) - x \log x - (2\gamma - 1) x$ in the divisor summatory
asymptotic, where $\gamma$ is the Euler–Mascheroni constant. -/
noncomputable def divisorError (x : ℝ) : ℝ :=
  divisorSummatory x - x * Real.log x - (2 * eulerMascheroniConstant - 1) * x

/-- **Tao's Optimization Constant 63a / Dirichlet divisor problem exponent**: the infimum
$$\alpha = \inf\{a \ge 0 : \Delta(x) = O(x^{a+\varepsilon}) \text{ for all } \varepsilon > 0\}.$$ -/
@[optimization_constant "63a"]
noncomputable def divisorProblemExponent : ℝ :=
  sInf {a : ℝ | 0 ≤ a ∧ ∀ ε > 0, divisorError =O[atTop] fun x => x ^ (a + ε)}

/-- $D(1) = d(1) = 1$. -/
@[category test, AMS 11]
theorem divisorSummatory_one : divisorSummatory 1 = 1 := by
  simp only [divisorSummatory, Nat.floor_one, Finset.Icc_self, Finset.sum_singleton, Nat.divisors_one,
    Finset.card_singleton, Nat.cast_one]

/-- Dirichlet's bound [Di49]: $\Delta(x) = O(x^{1/2})$. -/
@[category textbook, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000072"]
theorem divisor_error_dirichlet :
    divisorError =O[atTop] fun x => Real.sqrt x := by
  sorry

/--
The Dirichlet divisor problem: is it true that $\Delta(x) = O(x^{1/4 + \varepsilon})$ for every
$\varepsilon > 0$? (Equivalently, is the infimum of admissible exponents equal to $1/4$?)
-/
@[category research open, AMS 11]
theorem dirichlet_divisor_problem :
    ∀ ε > (0 : ℝ), divisorError =O[atTop] fun x => x ^ ((1 : ℝ) / 4 + ε) := by
  sorry

/--
Hardy's lower bound [Ha16]: $\Delta(x)$ is not $o(x^{1/4})$, so the exponent $1/4$ in the
Dirichlet divisor problem cannot be improved.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000072"]
theorem divisor_error_hardy :
    ¬ (divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 4)) := by
  sorry

/-- Hardy's lower bound [Ha16]: the divisor problem exponent is at least `1/4`. -/
@[category research solved, AMS 11]
theorem divisorProblemExponent_lower_bound : (1 / 4 : ℝ) ≤ divisorProblemExponent := by
  sorry

/-- The upper bound of Li and Yang [LY23]: the divisor problem exponent is at most
`0.3144831759741…`, recorded as `0.3144831760` after rounding up at the tenth decimal. -/
@[category research solved, AMS 11]
theorem divisorProblemExponent_upper_bound :
    divisorProblemExponent ≤ 0.3144831760 := by
  sorry

def divisorProblemExponent_eq.answer : ℝ := sorry

/-- What is the exact value of the Dirichlet divisor problem exponent? It is conjectured to
be `1/4`, which would match Hardy's lower bound. -/
@[category research open, question value, AMS 11]
theorem divisorProblemExponent_eq :
    divisorProblemExponent = divisorProblemExponent_eq.answer := by
  sorry

end DirichletDivisorProblem
