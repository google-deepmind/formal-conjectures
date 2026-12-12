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
# Gauss circle problem

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Gauss_circle_problem)
- [Tao's optimization constant 64a](https://teorth.github.io/optimizationproblems/constants/64a.html)
- [Hux2003] Huxley, M. N., *Exponential sums and lattice points III*, Proc. London Math. Soc.
  (3) 87 (2003), 591–609.
- [LY2023] Li, X. and Yang, X., *An improvement on Gauss's circle problem and Dirichlet's
  divisor problem*, [arXiv:2308.14859](https://arxiv.org/abs/2308.14859) (2023).
-/

@[expose] public section

open Filter

open scoped EuclideanGeometry Real Topology

/-  # Gauss Circle Problem

Consider a circle in $\mathbb{R}^2$ with center at the origin and radius $r\geq 0$.
Gauss's circle problem asks how many points there are inside this circle of the form
$(m, n)$ where $m$ and $n$ are both integers. Equivalently, how many pairs of integers
$m$ and $n$ are there such that
$$
  m^2 + n^2 \leq r^2.
$$
-/

namespace GaussCircleProblem

/--
Let $N(r)$ be the number of points $(m, n)$ within a circle of radius $r$,
where $m$ and $n$ are both integers.
-/
noncomputable abbrev N (r : ℝ) : ℕ :=
  { (m, n) : ℤ × ℤ | !₂[↑m, ↑n] ∈ Metric.closedBall (0 : ℝ²) r }.ncard

/--
Let $E(r)$ be the error term between the number of integral points inside the circle and the
area of the circle; that is $N(r) = \pi r^2 + E(r)$.
-/
noncomputable abbrev E (r : ℝ) : ℝ := N r - π * r ^ 2

/-- **Tao's Optimization Constant 64a / The Gauss circle problem exponent**: the smallest
exponent $\theta$ such that $N(r) = \pi r^2 + O(r^{\theta+\varepsilon})$ for every
$\varepsilon > 0$. -/
@[optimization_constant "64a"]
noncomputable def gaussCircleExponent : ℝ :=
  sInf {θ : ℝ | ∀ ε > 0, E =O[atTop] (fun r : ℝ => r ^ (θ + ε))}

/-- Hardy's lower bound: the exponent is at least `1 / 2`. -/
@[category research solved, AMS 11]
theorem gaussCircleExponent_lower_bound : (1 / 2 : ℝ) ≤ gaussCircleExponent := by
  sorry

/-- The upper bound `2θ* = 0.6289663519…` of Li and Yang [LY2023], rounded up to
`0.6289663520`; the earlier Huxley bound is `131/208 ≈ 0.6298`. -/
@[category research solved, AMS 11]
theorem gaussCircleExponent_upper_bound : gaussCircleExponent ≤ 0.6289663520 := by
  sorry

def gaussCircleExponent_eq.answer : ℝ := sorry

/-- What is the exact Gauss circle exponent? Hardy conjectured `1 / 2`. -/
@[category research open, question value, AMS 11]
theorem gaussCircleExponent_eq :
    gaussCircleExponent = gaussCircleExponent_eq.answer := by
  sorry

def mem_Ico_gaussCircleExponent.answer : ℝ := sorry

/-- How can the best known upper bound `0.6289663520` be improved? -/
@[category research open, question value, AMS 11]
theorem mem_Ico_gaussCircleExponent :
    mem_Ico_gaussCircleExponent.answer ∈ Set.Ico gaussCircleExponent 0.6289663520 := by
  sorry

/--
Gauss proved that
$$
  |E(r)|\leq 2\sqrt{2}\pi r,
$$
for sufficiently large $r$.

[Ha59]  Hardy, G. H. (1959). _Ramanujan: Twelve Lectures on Subjects Suggested by His Life and Work_(3rd ed.). New York: Chelsea Publishing Company. p. 67
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000072"]
theorem error_le : ∀ᶠ r in atTop, |E r| ≤ 2 * √2 * π * r := by
  sorry

/--
Hardy and Laundau independently found a lower bound by showing that
$$
  |E(r)| \neq o\left(r^{1/2}(\log r)^{1/4}\right)
$$
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000072"]
theorem error_not_isLittleO : ¬E =o[atTop] (fun r => √r * √√r.log) := by
  sorry

/--
It is conjectured that the correct bound is
$$
  |E(r)| = O\left(r^{1/2 + o(1)}\right)
$$

[Ha59]  Hardy, G. H. (1959). _Ramanujan: Twelve Lectures on Subjects Suggested by His Life and Work_(3rd ed.). New York: Chelsea Publishing Company. p. 67

See also https://arxiv.org/abs/2305.03549
-/
@[category research open, AMS 11]
theorem error_isBigO : ∃ (o : ℝ → ℝ) (_ : Tendsto o atTop (𝓝 0)),
    E =O[atTop] fun r => r ^ (1/2 + o r) := by
  sorry

/--
The value of $N(r)$ can be expressed as
$$
  N(r) = 1 + 4\sum_{i=0}^{\infty}\left(\left\lfloor\frac{r^2}{4i+1}\right\rfloor -
    \left\lfloor\frac{r^2}{4i + 3}\right\rfloor\right).
$$
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000072"]
theorem exact_form_floor (r : ℝ) (hr : 0 ≤ r) :
    N r = 1 + 4 * ∑' (i : ℕ), (⌊r ^ 2 / (4 * i + 1)⌋ - ⌊r ^ 2 / (4 * i + 3)⌋) := by
  sorry

end GaussCircleProblem
