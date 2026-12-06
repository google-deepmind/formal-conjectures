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
# Density hypothesis for Riemann zeta zeros

For $\frac{1}{2} \le \sigma \le 1$ and $T \ge 2$, let $N(\sigma, T)$ count the zeros
$\rho = \beta + i\gamma$ of $\zeta(s)$ (with multiplicity) inside $\sigma \le \beta \le 1$ and
$0 < \gamma \le T$. (Classical sources often count $|\gamma| \le T$; by conjugate symmetry of
$\zeta(s)$ and nonvanishing on $\mathbb{R} \cap [1/2, 1]$, this differs only by a factor of $2$ and
leaves $O_\varepsilon$ bounds unchanged.) The Density Hypothesis states that
$N(\sigma, T) = O_\varepsilon(T^{2(1 - \sigma) + \varepsilon})$ uniformly over
$\frac{1}{2} \le \sigma \le 1$ for every $\varepsilon > 0$. Either the Riemann Hypothesis or
Lindelöf's hypothesis implies this estimate. Unconditional bounds of the shape
$N(\sigma, T) = O_\varepsilon(T^{A(\sigma)(1 - \sigma) + \varepsilon})$ were proved by Ingham
(1940) with $A(\sigma) = \frac{3}{2 - \sigma}$, Huxley (1972) with
$A(\sigma) = \frac{3}{3\sigma - 1}$, and Guth and Maynard (2024) with
$A(\sigma) = \frac{15}{5\sigma + 3}$; combining Ingham's bound for $\sigma \le \frac{7}{10}$ with
Guth and Maynard's bound for $\sigma \ge \frac{7}{10}$ yields the uniform exponent $\frac{30}{13}$.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Lindel%C3%B6f_hypothesis#The_density_hypothesis)
- A. E. Ingham, *On the estimation of $N(\sigma, T)$*, Quart. J. Math. Oxford Ser. **11** (1940),
  DOI: `10.1093/qmath/os-11.1.201`.
- M. N. Huxley, *On the difference between consecutive primes*, Invent. Math. **15** (1972),
  164–170.
- L. Guth and J. Maynard, *New large value estimates for Dirichlet polynomials*, arXiv:2405.20552
  (2024).
-/

@[expose] public section

namespace DensityHypothesis

/-- Multiplicity-weighted count $N(\sigma, T)$ of zeros of $\zeta(s)$ inside
$\{s \in \mathbb{C} \mid \sigma \le \operatorname{Re}(s) \le 1 \text{ and } 0 <
\operatorname{Im}(s) \le T\}$ (half the symmetric count $|\operatorname{Im}(s)| \le T$). -/
noncomputable abbrev zetaZeroCount (σ T : ℝ) : ℕ :=
  Complex.zeroCountOn riemannZeta
    {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T}

/-- For nonpositive height $T \le 0$, the rectangle $0 < \operatorname{Im}(s) \le T$ is empty, so
`zetaZeroCount σ T = 0`. -/
@[category test, AMS 11 30]
theorem zetaZeroCount_eq_zero_of_nonpos {σ T : ℝ} (hT : T ≤ 0) :
    zetaZeroCount σ T = 0 :=
  Complex.zeroCountOn_eq_zero_of_forall_ne_zero fun _ hs => by linarith [hs.2.2.1, hs.2.2.2]

/-- Whenever $\sigma > 1$, the strip $\sigma \le \operatorname{Re}(s) \le 1$ is empty, so
`zetaZeroCount σ T = 0`. -/
@[category API, AMS 11 30]
theorem zetaZeroCount_eq_zero_of_one_lt {σ T : ℝ} (hσ : 1 < σ) :
    zetaZeroCount σ T = 0 :=
  Complex.zeroCountOn_eq_zero_of_forall_ne_zero fun _ hs => by linarith [hs.1, hs.2.1]

/-- If $\zeta(s)$ has no zeros in $\{s \in \mathbb{C} \mid \sigma \le \operatorname{Re}(s) \le 1
\text{ and } 0 < \operatorname{Im}(s) \le T\}$, then `zetaZeroCount σ T = 0`. -/
@[category API, AMS 11 30]
theorem zetaZeroCount_eq_zero_of_no_zeros {σ T : ℝ}
    (h : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 1 → 0 < s.im → s.im ≤ T → riemannZeta s ≠ 0) :
    zetaZeroCount σ T = 0 :=
  Complex.zeroCountOn_eq_zero_of_forall_ne_zero fun s hs => h s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

/-- Nonvanishing of $\zeta(s)$ on $\operatorname{Re}(s) \ge 1$ gives `zetaZeroCount 1 T = 0`. -/
@[category API, AMS 11 30]
theorem zetaZeroCount_one (T : ℝ) : zetaZeroCount 1 T = 0 :=
  zetaZeroCount_eq_zero_of_no_zeros fun _ hs1 _ _ _ => riemannZeta_ne_zero_of_one_le_re hs1

/-- Compactness guarantees that the counted zero set is finite for all
$\sigma, T \in \mathbb{R}$. -/
@[category API, AMS 11 30]
theorem zetaZeroSet_finite (σ T : ℝ) :
    {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0}.Finite := by
  have hK : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) ''
      (Set.Icc σ 1 ×ˢ Set.Icc 0 T)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  refine hK.inter_riemannZetaZeros_finite.subset fun s hs => ?_
  refine ⟨⟨(s.re, s.im), ⟨⟨hs.1, hs.2.1⟩, ⟨hs.2.2.1.le, hs.2.2.2.1⟩⟩, ?_⟩, hs.2.2.2.2⟩
  simp [mul_comm Complex.I, Complex.re_add_im]

/-- `zetaZeroCount σ T` is antitone in the abscissa $\sigma$. -/
@[category API, AMS 11 30]
theorem zetaZeroCount_anti_left {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) (T : ℝ) :
    zetaZeroCount σ₂ T ≤ zetaZeroCount σ₁ T := by
  refine Complex.zeroCountOn_mono (fun _ hs => ⟨hσ.trans hs.1, hs.2⟩) ?_
  simpa [and_assoc] using zetaZeroSet_finite σ₁ T

/-- `zetaZeroCount σ T` is monotone in the height $T$. -/
@[category API, AMS 11 30]
theorem zetaZeroCount_mono_right (σ : ℝ) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    zetaZeroCount σ T₁ ≤ zetaZeroCount σ T₂ := by
  refine Complex.zeroCountOn_mono
    (fun _ hs => ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.trans hT⟩) ?_
  simpa [and_assoc] using zetaZeroSet_finite σ T₂

/-- Density Hypothesis: for every $\varepsilon > 0$, there exists $C > 0$ such that
$N(\sigma, T) \le C \, T^{2(1 - \sigma) + \varepsilon}$ for all $\frac{1}{2} \le \sigma \le 1$
and $T \ge 2$. -/
@[category research open, AMS 11 30]
theorem density_hypothesis_zeta_zeros (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε) := by
  sorry

/-- Ingham's zero-density bound (1940): for every $\varepsilon > 0$, there exists $C > 0$ such that
$N(\sigma, T) \le C \, T^{\frac{3(1 - \sigma)}{2 - \sigma} + \varepsilon}$ for all
$\frac{1}{2} \le \sigma \le 1$ and $T \ge 2$. -/
@[category research solved, AMS 11 30]
theorem ingham_zero_density (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ ((3 * (1 - σ)) / (2 - σ) + ε) := by
  sorry

/-- Huxley's zero-density bound (1972): for every $\varepsilon > 0$, there exists $C > 0$ such that
$N(\sigma, T) \le C \, T^{\frac{3(1 - \sigma)}{3\sigma - 1} + \varepsilon}$ for all
$\frac{1}{2} \le \sigma \le 1$ and $T \ge 2$. -/
@[category research solved, AMS 11 30]
theorem huxley_zero_density (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ ((3 * (1 - σ)) / (3 * σ - 1) + ε) := by
  sorry

/-- Guth–Maynard sharp zero-density bound (2024, Theorem 1.2): for every $\varepsilon > 0$, there
exists $C > 0$ such that
$N(\sigma, T) \le C \, T^{\frac{15(1 - \sigma)}{5\sigma + 3} + \varepsilon}$ for all
$\frac{1}{2} \le \sigma \le 1$ and $T \ge 2$. -/
@[category research solved, AMS 11 30]
theorem guth_maynard_sharp_zero_density (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ ((15 * (1 - σ)) / (5 * σ + 3) + ε) := by
  sorry

/-- Guth–Maynard large-values estimate for Dirichlet polynomials (2024, Theorem 1.1): for every
$\varepsilon > 0$, there exists $C > 0$ such that for any $N \ge 1$, $T \ge 1$, $V > 0$,
coefficients $b : \mathbb{N} \to \mathbb{C}$ with $\|b_n\| \le 1$, and $1$-separated finite set
$W \subseteq [0, T]$ with $\|\sum_{N < n \le 2N} b_n n^{it}\| \ge V$ for all $t \in W$,
$|W| \le C \, N^\varepsilon (N^2 V^{-2} + T N^{12/5} V^{-4})$. -/
@[category research solved, AMS 11 30]
theorem guth_maynard_large_values (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (T V : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
        1 ≤ N → 1 ≤ T → 0 < V →
        (∀ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ≤ 1) →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
        (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
        (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), b n * (n : ℂ) ^ (Complex.I * (t : ℂ))‖) →
        (W.card : ℝ) ≤ C * (N : ℝ) ^ ε *
          ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) + T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)) := by
  sorry

/-- Guth–Maynard zero-density bound (2024): for every $\varepsilon > 0$, there exists $C > 0$ such
that $N(\sigma, T) \le C \, T^{\frac{30}{13}(1 - \sigma) + \varepsilon}$ for all
$\frac{1}{2} \le \sigma \le 1$ and $T \ge 2$. -/
@[category research solved, AMS 11 30]
theorem guth_maynard_zero_density (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ ((30 / 13 : ℝ) * (1 - σ) + ε) := by
  sorry

/-- Combining Ingham's bound for $\sigma \le \frac{7}{10}$ with Guth and Maynard's sharp bound for
$\sigma \ge \frac{7}{10}$ yields the uniform $\frac{30}{13}$ zero-density exponent across
$[\frac{1}{2}, 1]$. -/
@[category textbook, AMS 11 30]
theorem guth_maynard_of_ingham_and_sharp
    (hI : type_of% @ingham_zero_density)
    (hGM : type_of% @guth_maynard_sharp_zero_density) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ ((30 / 13 : ℝ) * (1 - σ) + ε) := by
  obtain ⟨CI, hCI, hI'⟩ := hI ε hε
  obtain ⟨CG, hCG, hGM'⟩ := hGM ε hε
  refine ⟨max CI CG, lt_max_of_lt_left hCI, fun σ T hσ12 hσ1 hT2 => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by linarith
  rcases le_or_gt σ (7 / 10) with hle | hgt
  · have hexp : (3 * (1 - σ)) / (2 - σ) + ε ≤ (30 / 13 : ℝ) * (1 - σ) + ε := by
      have hpos : (0 : ℝ) < 2 - σ := by linarith
      rw [add_le_add_iff_right, div_le_iff₀ hpos]
      nlinarith
    exact (hI' σ T hσ12 hσ1 hT2).trans (mul_le_mul (le_max_left CI CG)
      (Real.rpow_le_rpow_of_exponent_le hT1 hexp) (by positivity) (by positivity))
  · have hexp : (15 * (1 - σ)) / (5 * σ + 3) + ε ≤ (30 / 13 : ℝ) * (1 - σ) + ε := by
      have hpos : (0 : ℝ) < 5 * σ + 3 := by linarith
      rw [add_le_add_iff_right, div_le_iff₀ hpos]
      nlinarith
    exact (hGM' σ T hσ12 hσ1 hT2).trans (mul_le_mul (le_max_right CI CG)
      (Real.rpow_le_rpow_of_exponent_le hT1 hexp) (by positivity) (by positivity))

end DensityHypothesis
