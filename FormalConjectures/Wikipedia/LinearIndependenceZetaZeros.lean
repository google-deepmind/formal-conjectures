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
* [W11] M. W. Wong, *A linear independence conjecture and related topics on zeta zeros*,
  Math. Comput. Modelling **54** (2011), 2335–2340.
* [H22] A. E. Ho, *An effective Linear Independence Conjecture for the zeros of the Riemann zeta
  function*, preprint (2022).
* [RS94] M. Rubinstein and P. Sarnak, *Chebyshev's bias*, Experiment. Math. **3** (1994), 173–197.

Write the nontrivial zeros of the Riemann zeta function as $\rho = \beta + i\gamma$. The
**Linear Independence conjecture** (LI) asserts that the positive ordinates $\gamma > 0$ of the
nontrivial zeros are linearly independent over the rational numbers $\mathbb{Q}$.

The conjecture is widely used as a hypothesis in analytic number theory. For example, Rubinstein
and Sarnak's work on Chebyshev's bias [RS94] assumes the Generalized Riemann Hypothesis together
with LI for the zeros of Dirichlet $L$-functions; Montgomery's pair correlation conjecture is
consistent with LI. No nontrivial rational linear relation among the ordinates is known, and the
conjecture remains open.
-/

@[expose] public section

namespace LinearIndependenceZetaZeros

/-- The set of positive ordinates $\gamma > 0$ of nontrivial zeros $\beta + i\gamma$
($0 < \beta < 1$) of the Riemann zeta function. -/
def zetaPositiveOrdinates : Set ℝ :=
  {γ : ℝ | 0 < γ ∧ ∃ β : ℝ, 0 < β ∧ β < 1 ∧ riemannZeta ((β : ℂ) + (γ : ℂ) * Complex.I) = 0}

/-- Every positive ordinate is positive. -/
@[category API, AMS 11]
theorem pos_of_mem_zetaPositiveOrdinates {γ : ℝ} (hγ : γ ∈ zetaPositiveOrdinates) : 0 < γ :=
  hγ.1

/-- A real number $\gamma$ is a positive ordinate iff $\gamma > 0$ and $\beta + i\gamma$ is a
nontrivial zero of $\zeta$ for some $\beta \in (0, 1)$. -/
@[category API, AMS 11]
theorem mem_zetaPositiveOrdinates_iff (γ : ℝ) :
    γ ∈ zetaPositiveOrdinates ↔
      0 < γ ∧ ∃ β : ℝ, 0 < β ∧ β < 1 ∧ riemannZeta ((β : ℂ) + (γ : ℂ) * Complex.I) = 0 :=
  Iff.rfl

/-- Conjugate symmetry: if $\gamma$ is a positive ordinate, witnessed by a zero
$\beta + i\gamma$, then $\beta - i\gamma$ is also a zero of $\zeta$. -/
@[category test, AMS 11]
theorem neg_im_zero_of_mem {γ : ℝ} (hγ : γ ∈ zetaPositiveOrdinates) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      riemannZeta ((β : ℂ) + ((-γ : ℝ) : ℂ) * Complex.I) = 0 := by
  obtain ⟨-, β, hβ0, hβ1, hz⟩ := hγ
  refine ⟨β, hβ0, hβ1, ?_⟩
  have h := riemannZeta_conj ((β : ℂ) + (γ : ℂ) * Complex.I)
  rw [hz, map_zero] at h
  rw [← h]
  congr 1
  simp [map_add, map_mul, Complex.conj_I]

/-- No positive ordinate is zero (in particular each single ordinate is linearly independent
over $\mathbb{Q}$). -/
@[category test, AMS 11]
theorem zero_notMem_zetaPositiveOrdinates : (0 : ℝ) ∉ zetaPositiveOrdinates := by
  intro h
  exact lt_irrefl (0 : ℝ) h.1

/-- If $\gamma$ is a positive ordinate then $q \gamma \ne 0$ for every nonzero rational $q$. -/
@[category test, AMS 11]
theorem rat_mul_ne_zero_of_mem {γ : ℝ} (hγ : γ ∈ zetaPositiveOrdinates) {q : ℚ} (hq : q ≠ 0) :
    (q : ℝ) * γ ≠ 0 :=
  mul_ne_zero (Rat.cast_ne_zero.mpr hq) hγ.1.ne'

/--
**The Linear Independence Conjecture (LI)** ([W11], [RS94]).

The positive ordinates $\gamma > 0$ of the nontrivial zeros of the Riemann zeta function are
linearly independent over $\mathbb{Q}$.
-/
@[category research open, AMS 11]
theorem linear_independence_conjecture :
    LinearIndependent ℚ ((↑) : zetaPositiveOrdinates → ℝ) := by
  sorry

end LinearIndependenceZetaZeros
