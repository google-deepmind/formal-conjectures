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

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.Ideal.Int

/-!
# The Dedekind zeta function of `ℚ`

This file records that `ℚ` has a unique ideal of each norm, so Mathlib's
`NumberField.dedekindZeta ℚ` agrees with `riemannZeta` on $\operatorname{Re} s > 1$.
It also records the identity theorem used to uniquely continue a Dedekind zeta
function off the line $\operatorname{Re} s > 1$.
-/

@[expose] public section

open Complex NumberField

/-- Two functions holomorphic on $\mathbb{C} \setminus \{1\}$ that agree on
$\operatorname{Re} s > 1$ agree on $\mathbb{C} \setminus \{1\}$. -/
theorem eqOn_compl_one_of_eqOn_re_gt_one {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {1}ᶜ) (hg : DifferentiableOn ℂ g {1}ᶜ)
    (hfg : ∀ s : ℂ, 1 < s.re → f s = g s) : Set.EqOn f g {1}ᶜ := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (hf.analyticOnNhd isOpen_compl_singleton) (hg.analyticOnNhd isOpen_compl_singleton)
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
    (z₀ := 2) (by norm_num) ?_
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
  exact hfg s hs

/-- `ℚ` has exactly one ideal of each norm. -/
theorem card_ideal_rat (n : ℕ) :
    Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  set e : 𝓞 ℚ →+* ℤ := Rat.ringOfIntegersEquiv.toRingHom
  set e' : ℤ →+* 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm.toRingHom
  have hc : e.comp e' = RingHom.id ℤ := by ext; simp [e, e']
  have hc' : e'.comp e = RingHom.id _ := by ext; simp [e, e']
  have hnorm (I : Ideal (𝓞 ℚ)) : Ideal.absNorm (I.map e) = Ideal.absNorm I := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I _ Rat.ringOfIntegersEquiv rfl).toEquiv.symm
  have hspan : Ideal.absNorm (Ideal.span {(n : ℤ)}) = n := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact Int.card_ideal_quot n
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨(Ideal.span {(n : ℤ)}).map e', ?_⟩, fun ⟨I, hI⟩ ↦ Subtype.ext ?_⟩
  · rw [← hnorm, Ideal.map_map, hc, Ideal.map_id, hspan]
  · have h : I.map e = Ideal.span {(n : ℤ)} := by
      rw [← Int.ideal_span_absNorm_eq_self (I.map e), hnorm, hI]
    show I = (Ideal.span {(n : ℤ)}).map e'
    rw [← h, Ideal.map_map, hc', Ideal.map_id]

/-- Mathlib's `dedekindZeta ℚ` is `riemannZeta` on $\operatorname{Re} s > 1`. -/
theorem dedekindZeta_rat {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta ℚ s = riemannZeta s := by
  rw [NumberField.dedekindZeta, ← LSeries_one_eq_riemannZeta hs]
  exact LSeries_congr (fun {n} _ ↦ by simp [card_ideal_rat n]) s
