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
# Erdős Problem 908

*References:*
- [erdosproblems.com/908](https://www.erdosproblems.com/908)
- [Er81b] Erdős, P., *My Scottish Book 'Problems'*. The Scottish Book (1981), 27-35.
- [Er82e] Erdős, P., *Some of my favourite problems which recently have been solved*. (1982),
  59-79.
- [La80] Laczkovich, M., *Functions with measurable differences*. Acta Math. Acad. Sci. Hungar.
  (1980), 217-235.
-/

@[expose] public section

open MeasureTheory

namespace Erdos908

/--
Let $f:\mathbb{R}\to \mathbb{R}$ be such that $f(x+h)-f(x)$ is measurable for every $h>0$. Is it
true that
$$f=g+h+r$$
where $g$ is measurable, $h$ is additive (so $h(x+y)=h(x)+h(y)$), and $r(x+h)-r(x)=0$ for every
$h$ and almost all (depending on $h$) $x$?

A conjecture of de Bruijn and Erdős. Answered in the affirmative by Laczkovich [La80].

Measurable means Lebesgue measurable, which is formalised as `AEMeasurable` with respect to the
Lebesgue measure. The problem page asks for $g$ continuous; that version is false, see
`erdos_908.variants.continuous`.
-/
@[category research solved, question, AMS 26 28 39]
theorem erdos_908 :
    ∀ f : ℝ → ℝ, (∀ h : ℝ, 0 < h → AEMeasurable fun x ↦ f (x + h) - f x) →
      ∃ g a r : ℝ → ℝ, AEMeasurable g ∧ (∀ x y, a (x + y) = a x + a y) ∧
        (∀ h : ℝ, ∀ᵐ x, r (x + h) - r x = 0) ∧ f = g + a + r := by
  sorry

/--
The decomposition $f=g+h+r$ of `erdos_908` does not always exist with $g$ continuous.

For example, let $f$ be the indicator function of $[0,1]$ and suppose $f=g+h+r$. For every $t$,
the function $x\mapsto f(x+t)-f(x)-h(t)$ agrees almost everywhere with the continuous function
$x\mapsto g(x+t)-g(x)$. This is impossible for $t=1/2$, since $f(x+1/2)-f(x)$ equals $1$ on
$(-1/2,0)$ and $0$ on $(0,1/2)$.
-/
@[category research solved, AMS 26 28 39]
theorem erdos_908.variants.continuous :
    ¬ ∀ f : ℝ → ℝ, (∀ h : ℝ, 0 < h → AEMeasurable fun x ↦ f (x + h) - f x) →
      ∃ g a r : ℝ → ℝ, Continuous g ∧ (∀ x y, a (x + y) = a x + a y) ∧
        (∀ h : ℝ, ∀ᵐ x, r (x + h) - r x = 0) ∧ f = g + a + r := by
  intro H
  obtain ⟨g, a, r, hg, ha, hr, hf⟩ := H ((Set.Icc 0 1).indicator fun _ ↦ 1) fun h _ ↦
    (((measurable_const.indicator measurableSet_Icc).comp (measurable_add_const h)).sub
      (measurable_const.indicator measurableSet_Icc)).aemeasurable
  have hG : ∀ᵐ x : ℝ, g (x + 1 / 2) - g x =
      (Set.Icc 0 1).indicator (fun _ ↦ 1) (x + 1 / 2) -
        (Set.Icc 0 1).indicator (fun _ ↦ 1) x - a (1 / 2) := by
    filter_upwards [hr (1 / 2)] with x hx
    simp only [hf, Pi.add_apply, ha]
    linarith
  have hc : Continuous fun x ↦ g (x + 1 / 2) - g x := by fun_prop
  -- The continuous function `g (x + 1 / 2) - g x` takes two different values at `0`.
  have h1 := Measure.eqOn_Ioc_of_ae_eq (μ := volume) (a := -1 / 2) (b := 0)
    (g := fun _ ↦ 1 - a (1 / 2)) (by
      filter_upwards [ae_restrict_of_ae hG, ae_restrict_mem measurableSet_Ioc,
        Measure.ae_ne _ 0] with x hx h h0
      grind [Set.indicator_apply]) hc.continuousOn continuousOn_const
  have h2 := Measure.eqOn_Ico_of_ae_eq (μ := volume) (a := 0) (b := 1 / 2)
    (g := fun _ ↦ -a (1 / 2)) (by
      filter_upwards [ae_restrict_of_ae hG, ae_restrict_mem measurableSet_Ico] with x hx h
      grind [Set.indicator_apply]) hc.continuousOn continuousOn_const
  linarith [h1 (x := 0) (by norm_num), h2 (x := 0) (by norm_num)]

end Erdos908
