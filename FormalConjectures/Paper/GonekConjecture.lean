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
# Gonek's conjecture on the negative second moment of $\zeta'(\rho)$

Let $\zeta(s)$ denote the Riemann zeta function. Assuming the Riemann Hypothesis and that all
non-trivial zeros $\rho = \tfrac{1}{2} + i\gamma$ of $\zeta(s)$ are simple, S. M. Gonek (1989)
conjectured that the discrete negative second moment of the derivative $\zeta'(\rho)$ satisfies
$$
  \sum_{0 < \gamma \le T} \frac{1}{|\zeta'(\rho)|^2} \sim \frac{3}{\pi^3} T
  \qquad (T \to \infty).
$$
The same asymptotic constant $3/\pi^3$ was later recovered independently from random matrix theory
by Hughes, Keating, and O'Connell (2000). Assuming the Riemann Hypothesis and simplicity of zeros,
Milinovich and Ng (2011) proved the lower bound
$\sum_{0 < \gamma \le T} |\zeta'(\rho)|^{-2} \ge (\tfrac{3}{2\pi^3} - o(1)) T$, which is half
of Gonek's conjectured constant; the full asymptotic remains open.

*References:*
- S. M. Gonek, *On negative moments of the Riemann zeta-function*, Mathematika **36** (1989),
  71–88.
- C. P. Hughes, J. P. Keating, and N. O'Connell, *Random matrix theory and the derivative of the
  Riemann zeta function*, Proc. R. Soc. Lond. A **456** (2000), 2611–2627.
- M. B. Milinovich and N. Ng, *A note on a conjecture of Gonek*, Funct. Approx. Comment. Math.
  **46** (2012), 177–187, [arXiv:1106.1160](https://arxiv.org/abs/1106.1160).
-/

@[expose] public section

open Complex Filter Real
open scoped Asymptotics

namespace GonekConjecture

/-- The set of zeros of the Riemann zeta function on the critical line $\operatorname{Re}(s) = 1/2$
with imaginary part in $(0, T]$. -/
def criticalLineZeros (T : ℝ) : Set ℂ :=
  {s : ℂ | s.re = 1 / 2 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0}

/-- All non-trivial zeros of the Riemann zeta function (those with $0 < \operatorname{Re}(s) < 1$)
are simple, i.e., $\zeta'(s) \neq 0$ whenever $\zeta(s) = 0$ in the critical strip. -/
def SimpleZetaZeros : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → deriv riemannZeta s ≠ 0

/-- Compactness of the closed segment $\{1/2\} \times [0, T]$ guarantees that
`criticalLineZeros T` is finite for every $T \in \mathbb{R}$. -/
@[category API, AMS 11 30]
theorem criticalLineZeros_finite (T : ℝ) : (criticalLineZeros T).Finite := by
  have hK : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) ''
      (Set.Icc (1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc 0 T)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  refine hK.inter_riemannZetaZeros_finite.subset fun s hs => ?_
  refine ⟨⟨(s.re, s.im), ⟨⟨hs.1.ge, hs.1.le⟩, ⟨hs.2.1.le, hs.2.2.1⟩⟩, ?_⟩, hs.2.2.2⟩
  simp [mul_comm Complex.I, Complex.re_add_im]

/-- The discrete negative second moment of $\zeta'(\rho)$ over critical-line zeros up to height
$T$:
$$
  J_{-1}(T) = \sum_{\substack{\rho = 1/2 + i\gamma \\ 0 < \gamma \le T \\ \zeta(\rho) = 0}}
    \frac{1}{|\zeta'(\rho)|^2}.
$$ -/
noncomputable def gonekSum (T : ℝ) : ℝ :=
  ∑ s ∈ (criticalLineZeros_finite T).toFinset, (‖deriv riemannZeta s‖ ^ 2)⁻¹

/-- For $T \le 0$, the interval $(0, T]$ is empty, so `criticalLineZeros T = ∅`. -/
@[category test, AMS 11 30]
theorem criticalLineZeros_eq_empty_of_nonpos {T : ℝ} (hT : T ≤ 0) :
    criticalLineZeros T = ∅ := by
  ext s
  simp only [criticalLineZeros, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hpos, hle, _⟩
  linarith

/-- For $T \le 0$, the Gonek sum `gonekSum T` vanishes. -/
@[category test, AMS 11 30]
theorem gonekSum_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) :
    gonekSum T = 0 := by
  unfold gonekSum
  have h : (criticalLineZeros_finite T).toFinset = ∅ := by
    ext s
    simp [criticalLineZeros_eq_empty_of_nonpos hT]
  rw [h, Finset.sum_empty]

/-- Every term in `gonekSum T` is nonnegative, so `0 ≤ gonekSum T` for all $T \in \mathbb{R}$. -/
@[category API, AMS 11 30]
theorem gonekSum_nonneg (T : ℝ) : 0 ≤ gonekSum T :=
  Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (sq_nonneg _)

/-- The Gonek sum `gonekSum T` is monotone nondecreasing in $T$. -/
@[category API, AMS 11 30]
theorem gonekSum_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    gonekSum T₁ ≤ gonekSum T₂ := by
  unfold gonekSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => inv_nonneg.mpr (sq_nonneg _))
  intro s hs
  rw [Set.Finite.mem_toFinset] at hs ⊢
  exact ⟨hs.1, hs.2.1, hs.2.2.1.trans h, hs.2.2.2⟩

/-- **Gonek's conjecture** (1989): Assuming the Riemann Hypothesis and that all non-trivial zeros
of $\zeta(s)$ are simple,
$$
  \sum_{0 < \gamma \le T} \frac{1}{|\zeta'(1/2 + i\gamma)|^2} \sim \frac{3}{\pi^3} T
  \qquad (T \to \infty).
$$ -/
@[category research open, AMS 11 30]
theorem gonek_conjecture (hRH : RiemannHypothesis) (hSimple : SimpleZetaZeros) :
    gonekSum ~[atTop] fun T ↦ (3 / π ^ 3) * T := by
  sorry

end GonekConjecture
