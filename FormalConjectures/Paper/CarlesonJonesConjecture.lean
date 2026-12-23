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
# The Carleson–Jones Conjecture on the Bounded Integral Means Spectrum

Let $\mathbb{D}$ be the open unit disk and let $\mathcal{S}_b$ be the class of bounded univalent
functions on $\mathbb{D}$. For $f \in \mathcal{S}_b$ and $t \in \mathbb{R}$, the integral means
spectrum is
$$\beta_f(t) = \limsup_{r \to 1^-}
  \frac{\log \int_0^{2\pi} |f'(r e^{i\theta})|^t \, d\theta}{\log \frac{1}{1-r}}.$$
The universal bounded spectrum is $B_b(t) = \sup_{f \in \mathcal{S}_b} \beta_f(t)$.

Carleson and Jones proved that $B_b(1)$ equals the coefficient exponent of bounded univalent
functions: if $\gamma$ is the infimum of all $\alpha$ such that $a_n = O(n^{\alpha-1})$ for every
bounded univalent $f(z) = \sum a_n z^n$, then $\gamma = B_b(1)$. Equivalently,
$$\sup_{f \in \mathcal{S}_b} \limsup_{n \to \infty} \frac{\log |a_n|}{\log n} = B_b(1) - 1.$$
They conjectured that $B_b(1) = 1/4$, or equivalently that the coefficient exponent is $3/4$
in the sense that the maximal coefficients decay like $n^{-3/4}$. The conjecture remains open.
The best published bounds place $B_b(1)$ strictly between $0.23$ and $0.49$.

*References:*
- L. Carleson and P. W. Jones, *On coefficient problems for univalent functions and conformal
  dimension*, Duke Math. J. **66** (1992), 169–206.
- N. G. Makarov and C. Pommerenke, *On coefficients, boundary size and Hölder domains*,
  Ann. Acad. Sci. Fenn. Math. **22** (1997), 305–312.
- H. Hedenmalm and S. Shimorin, *Weighted Bergman spaces and the integral means spectrum of
  conformal mappings*, Duke Math. J. **127** (2005), 341–393.
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology

namespace CarlesonJonesConjecture

/-- The open unit disk. -/
noncomputable def unitDisk : Set ℂ := Metric.ball (0 : ℂ) 1

/-- Bounded univalent functions on the unit disk. -/
structure IsBoundedUnivalent (f : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f unitDisk
  injOn : InjOn f unitDisk
  bounded : Bornology.IsBounded (f '' unitDisk)

/-- The integral mean $\int_0^{2\pi} |f'(r e^{i\theta})|^t \, d\theta$. -/
noncomputable def integralMean (f : ℂ → ℂ) (t r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv f (r * exp (I * θ))‖ ^ t

/-- The integral means spectrum
$\beta_f(t) = \limsup_{r \to 1^-} \log I(r) / \log\bigl(1/(1-r)\bigr)$. -/
noncomputable def integralMeansSpectrum (f : ℂ → ℂ) (t : ℝ) : ℝ :=
  limsup (fun r => Real.log (integralMean f t r) / |Real.log (1 - r)|) (𝓝[Iio 1] (1 : ℝ))

/-- The universal bounded integral means spectrum $B_b(t)$, valued in `EReal` so that the
supremum is defined even before an a priori upper bound is known. -/
noncomputable def universalBoundedIntegralMeansSpectrum (t : ℝ) : EReal :=
  sSup { β : EReal | ∃ f : ℂ → ℂ, IsBoundedUnivalent f ∧ β = integralMeansSpectrum f t }

/-- The identity is bounded and univalent on the unit disk. -/
@[category test, AMS 30]
theorem isBoundedUnivalent_id : IsBoundedUnivalent id := by
  refine ⟨differentiableOn_id, injOn_id _, ?_⟩
  simpa [unitDisk] using (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1))

/-- For the identity, the integral mean at exponent $1$ equals $2\pi$. -/
@[category test, AMS 30]
theorem integralMean_id (r : ℝ) : integralMean id 1 r = 2 * Real.pi := by
  simp [integralMean]

/-- The identity has integral means spectrum $0$ at every real exponent. -/
@[category test, AMS 30]
theorem integralMeansSpectrum_id (t : ℝ) : integralMeansSpectrum id t = 0 := by
  have hmean : ∀ r, integralMean id t r = 2 * Real.pi := by
    intro r
    simp [integralMean]
  have hsub : Tendsto (fun r : ℝ => 1 - r) (𝓝[Iio 1] (1 : ℝ)) (𝓝[Ioi 0] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun r hr => mem_Ioi.mpr (sub_pos.mpr hr))
    simpa using ((continuous_sub_left (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds
  have habs : Tendsto (fun r : ℝ => |Real.log (1 - r)|) (𝓝[Iio 1] (1 : ℝ)) atTop :=
    tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)
  have hconst : (fun r => Real.log (integralMean id t r) / |Real.log (1 - r)|) =
      fun r => Real.log (2 * Real.pi) / |Real.log (1 - r)| := by
    funext r
    simp [hmean]
  rw [integralMeansSpectrum, hconst]
  exact (tendsto_const_nhds.div_atTop habs).limsup_eq

/-- The universal bounded spectrum at $1$ is at least $0$, since the identity has spectrum $0$. -/
@[category test, AMS 30]
theorem zero_le_universalBoundedIntegralMeansSpectrum_one :
    (0 : EReal) ≤ universalBoundedIntegralMeansSpectrum 1 := by
  have hmem : (0 : EReal) ∈
      { β : EReal | ∃ f : ℂ → ℂ, IsBoundedUnivalent f ∧ β = integralMeansSpectrum f 1 } :=
    ⟨id, isBoundedUnivalent_id, by simp [integralMeansSpectrum_id]⟩
  exact le_sSup hmem

/-- Nonzero scalar multiples of bounded univalent functions remain bounded and univalent. -/
@[category test, AMS 30]
theorem isBoundedUnivalent_const_mul {c : ℂ} (hc : c ≠ 0) {f : ℂ → ℂ}
    (hf : IsBoundedUnivalent f) : IsBoundedUnivalent (fun z => c * f z) := by
  refine ⟨hf.differentiableOn.const_mul c, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hf.injOn hx hy (mul_left_cancel₀ hc hxy)
  · have himage : (fun z => c * f z) '' unitDisk = (fun w => c * w) '' (f '' unitDisk) := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨f z, ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨u, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, rfl⟩
    rw [himage]
    exact hf.bounded.image (ContinuousLinearMap.mul ℂ ℂ c)

/-- **Carleson–Jones conjecture** (1992): the universal integral means spectrum of bounded
univalent functions satisfies $B_b(1) = 1/4$. -/
@[category research open, AMS 30]
theorem carleson_jones_conjecture :
    universalBoundedIntegralMeansSpectrum 1 = (1 / 4 : ℝ) := by
  sorry

end CarlesonJonesConjecture
