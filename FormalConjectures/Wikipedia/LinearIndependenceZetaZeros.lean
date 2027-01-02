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
# The Linear Independence Conjecture for the Zeros of the Riemann Zeta Function

*References:*
* [RS94] M. Rubinstein and P. Sarnak, *Chebyshev's bias*, Experiment. Math. **3** (1994), 173–197,
  [pdf](https://personal.math.ubc.ca/~gerg/teaching/592-Fall2018/papers/1994.Rubinstein.pdf).
* [La23] Y. Lamzouri, *An effective Linear Independence conjecture for the zeros of the Riemann
  zeta function and applications*, [arXiv:2311.04860](https://arxiv.org/abs/2311.04860).
* [Mi] M. B. Milinovich, *Report on the Linear Independence Conjecture*,
  [Oberwolfach Report](https://ems.press/content/serial-article-files/46657?nt=1#page=37).

Write the nontrivial zeros of the Riemann zeta function as $\rho = \beta + i\gamma$. The
**Linear Independence conjecture** (LI) asserts that the positive ordinates $\gamma > 0$ of the
nontrivial zeros, counted with multiplicity, are linearly independent over $\mathbb{Q}$.

Indexing the family by complex nontrivial zeros $\rho$ with $\operatorname{Im} \rho > 0$
together with multiplicity preserves both simplicity of zeros and the Riemann Hypothesis as
consequences of LI: a multiple zero or a symmetric pair $\beta + i\gamma$, $1 - \beta + i\gamma$
($\beta \ne 1/2$) would yield two distinct indices with the same ordinate $\gamma$ and hence a
nontrivial $\mathbb{Q}$-linear relation $\gamma - \gamma = 0$.

No nontrivial rational linear relation among the ordinates is known, and the conjecture remains
open.
-/

@[expose] public section

namespace LinearIndependenceZetaZeros

/-- The set of nontrivial zeros $\rho = \beta + i\gamma$ ($0 < \beta < 1$, $\gamma > 0$) of
the Riemann zeta function in the upper half-plane. -/
def zetaNontrivialZerosPosIm : Set ℂ :=
  {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ riemannZeta ρ = 0}

/-- The index type of nontrivial zeros of $\zeta$ in the upper half-plane counted with
multiplicity, where each zero $\rho$ appears `analyticOrderNatAt riemannZeta ρ` times. -/
abbrev ZetaZeroWithMult : Type :=
  Σ ρ : zetaNontrivialZerosPosIm, Fin (analyticOrderNatAt riemannZeta ρ.1)

/-- Every nontrivial zero in `zetaNontrivialZerosPosIm` has positive imaginary part. -/
@[category API, AMS 11]
theorem im_pos_of_mem_zetaNontrivialZerosPosIm {ρ : ℂ} (hρ : ρ ∈ zetaNontrivialZerosPosIm) :
    0 < ρ.im :=
  hρ.2.2.1

/-- Conjugate symmetry: if $\rho$ is a nontrivial zero of $\zeta$ in the upper half-plane,
then $\bar{\rho}$ is a nontrivial zero in the lower half-plane. -/
@[category test, AMS 11]
theorem conj_zero_of_mem {ρ : ℂ} (hρ : ρ ∈ zetaNontrivialZerosPosIm) :
    0 < (starRingEnd ℂ ρ).re ∧ (starRingEnd ℂ ρ).re < 1 ∧
      (starRingEnd ℂ ρ).im < 0 ∧ riemannZeta (starRingEnd ℂ ρ) = 0 := by
  obtain ⟨hre0, hre1, him, hz⟩ := hρ
  refine ⟨by simpa using hre0, by simpa using hre1, by simpa using him, ?_⟩
  rw [riemannZeta_conj, hz, map_zero]

/-- No element of `zetaNontrivialZerosPosIm` has imaginary part $0$. -/
@[category test, AMS 11]
theorem im_ne_zero_of_mem {ρ : ℂ} (hρ : ρ ∈ zetaNontrivialZerosPosIm) : ρ.im ≠ 0 :=
  hρ.2.2.1.ne'

/-- If $\rho$ is a nontrivial zero with $\operatorname{Im} \rho > 0$, then
$q \operatorname{Im} \rho \ne 0$ for every nonzero rational $q$. -/
@[category test, AMS 11]
theorem rat_mul_im_ne_zero_of_mem {ρ : ℂ} (hρ : ρ ∈ zetaNontrivialZerosPosIm) {q : ℚ}
    (hq : q ≠ 0) : (q : ℝ) * ρ.im ≠ 0 :=
  mul_ne_zero (Rat.cast_ne_zero.mpr hq) hρ.2.2.1.ne'

/--
**The Linear Independence Conjecture (LI)** ([RS94], [La23], [Mi]).

The positive ordinates $\gamma = \operatorname{Im} \rho > 0$ of the nontrivial zeros of the
Riemann zeta function, counted with multiplicity, are linearly independent over $\mathbb{Q}$.
-/
@[category research open, AMS 11]
theorem linear_independence_conjecture :
    LinearIndependent ℚ (fun x : ZetaZeroWithMult => x.1.1.im) := by
  sorry

end LinearIndependenceZetaZeros
