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
# Fatou's conjecture (density of hyperbolicity)

A rational map $f : \widehat{\mathbb{C}} \to \widehat{\mathbb{C}}$ of degree $d \ge 2$ on the
Riemann sphere $\widehat{\mathbb{C}} = \mathbb{C} \cup \{\infty\}$ is *hyperbolic* if every
critical point of $f$ converges under iteration to an attracting periodic cycle. Fatou's
conjecture (also called the *density of hyperbolicity conjecture*, or Conjecture HD in McMullen's
survey) asserts that hyperbolic maps are dense in the space of rational maps of degree $d$ for
every $d \ge 2$, as well as in the quadratic family $z \mapsto z^2 + c$ and in the space of
complex polynomials of degree $d$.

The real quadratic case was proved independently by Graczyk–Świątek and Lyubich (1997), and the
case of real polynomials with all critical points real was proved by Kozlovski, Shen, and van
Strien (2007). (A proof of the general rational-map conjecture was announced in December 2026 and
awaits independent verification; the complex conjectures are retained as open pending review.)

*References:*
- [Wikipedia: Fatou conjecture](https://en.wikipedia.org/wiki/Fatou_conjecture)
- C. T. McMullen, *Frontiers in complex dynamics*, Bull. Amer. Math. Soc. 31 (1994), 155–172,
  [arXiv:math/9410221](https://arxiv.org/abs/math/9410221) (Conjecture HD)
- J. Milnor, *Dynamics in one complex variable: introductory lectures*,
  [arXiv:math/9201272](https://arxiv.org/abs/math/9201272)
- O. Kozlovski, W. Shen, and S. van Strien, *Rigidity for real polynomials*, Ann. of Math. (2)
  165 (2007), 749–841, [Annals](https://annals.math.princeton.edu/2007/165-3/p03)
- O. Kozlovski, W. Shen, and S. van Strien, *Density of hyperbolicity in dimension one*,
  Ann. of Math. (2) 166 (2007), 145–182, [Annals](https://annals.math.princeton.edu/2007/166-1/p04)
-/

@[expose] public section

open Topology Filter Polynomial

namespace FatouConjecture

/-! ### Rational maps on the Riemann sphere -/

/-- The complex polynomial of degree at most `d` with coefficient vector `c : Fin (d + 1) → ℂ`. -/
noncomputable def coeffToPoly {d : ℕ} (c : Fin (d + 1) → ℂ) : Polynomial ℂ :=
  ∑ k : Fin (d + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)

/-- A pair of coefficient vectors `(a, b)` encoding two complex polynomials of degree at most
`d`. -/
abbrev RatMapParam (d : ℕ) : Type := (Fin (d + 1) → ℂ) × (Fin (d + 1) → ℂ)

/-- The subset of `RatMapParam d` representing coprime polynomial pairs `(P, Q)` of exact degree
`max P.natDegree Q.natDegree = d`. Projective scaling `(P, Q) ↦ (cP, cQ)` (`c ≠ 0`) is a
continuous open surjection onto the projective moduli space $\mathrm{Rat}_d$, so density in
`ratMapSet d` is equivalent to density in $\mathrm{Rat}_d$. -/
def ratMapSet (d : ℕ) : Set (RatMapParam d) :=
  {p | IsCoprime (coeffToPoly p.1) (coeffToPoly p.2) ∧
    max (coeffToPoly p.1).natDegree (coeffToPoly p.2).natDegree = d}

open scoped Classical in
/-- Evaluation of the rational map `P / Q` represented by `p : RatMapParam d` on the Riemann
sphere `OnePoint ℂ`. Finite poles map to `∞`, and `∞` maps to `a_d / b_d` when the degree-`d`
coefficient `b_d` of `Q` is nonzero, and to `∞` otherwise. -/
noncomputable def evalRatMap {d : ℕ} (p : RatMapParam d) : OnePoint ℂ → OnePoint ℂ
  | OnePoint.some z =>
      let q := (coeffToPoly p.2).eval z
      if q = 0 then OnePoint.infty else OnePoint.some ((coeffToPoly p.1).eval z / q)
  | OnePoint.infty =>
      let b := p.2 (Fin.last d)
      if b = 0 then OnePoint.infty else OnePoint.some (p.1 (Fin.last d) / b)

/-! ### Local charts, critical points, and hyperbolicity -/

open scoped Classical in
/-- Standard local holomorphic chart centered at `z₀ : OnePoint ℂ`, sending `0 : ℂ` to `z₀`:
`t ↦ a + t` at a finite point `a`, and `t ↦ t⁻¹` (with `0 ↦ ∞`) at `∞`. -/
noncomputable def toLocalChart (z₀ : OnePoint ℂ) (t : ℂ) : OnePoint ℂ :=
  match z₀ with
  | OnePoint.some a => OnePoint.some (a + t)
  | OnePoint.infty => if t = 0 then OnePoint.infty else OnePoint.some t⁻¹

/-- Inverse local holomorphic chart centered at `w₀ : OnePoint ℂ`, sending `w₀` to `0 : ℂ`. -/
noncomputable def fromLocalChart (w₀ : OnePoint ℂ) (w : OnePoint ℂ) : ℂ :=
  match w₀, w with
  | OnePoint.some b, OnePoint.some y => y - b
  | OnePoint.infty, OnePoint.some y => y⁻¹
  | _, OnePoint.infty => 0

/-- The local chart representative of `f : OnePoint ℂ → OnePoint ℂ` at `z₀`, expressing `f`
near `z₀` as a map `ℂ → ℂ` sending `0` to `0`. -/
noncomputable def localChartRep (f : OnePoint ℂ → OnePoint ℂ) (z₀ : OnePoint ℂ) (t : ℂ) : ℂ :=
  fromLocalChart (f z₀) (f (toLocalChart z₀ t))

/-- A point `z : OnePoint ℂ` is a critical point of `f` if its local chart representative at `z`
is complex-differentiable at `0` with derivative `0`. This uniformly captures finite critical
points, multiple poles, and critical points at `∞`. -/
def IsCriticalPt (f : OnePoint ℂ → OnePoint ℂ) (z : OnePoint ℂ) : Prop :=
  DifferentiableAt ℂ (localChartRep f z) 0 ∧ deriv (localChartRep f z) 0 = 0

/-- A point `z : OnePoint ℂ` is an attracting periodic point of period `p` for `f` if `p > 0`,
`f^[p] z = z`, and the multiplier `deriv (localChartRep f^[p] z) 0` exists and has modulus
strictly less than `1`. -/
def IsAttractingPeriodicPt (f : OnePoint ℂ → OnePoint ℂ) (p : ℕ) (z : OnePoint ℂ) : Prop :=
  0 < p ∧ Function.IsPeriodicPt f p z ∧
    DifferentiableAt ℂ (localChartRep f^[p] z) 0 ∧
    ‖deriv (localChartRep f^[p] z) 0‖ < 1

/-- A map `f : OnePoint ℂ → OnePoint ℂ` is *hyperbolic* if every critical point `c` of `f`
converges under iteration to an attracting periodic cycle of `f` (equivalently, `f^[p * k] c → z`
as `k → ∞` for some attracting `p`-periodic point `z`). -/
def IsHyperbolic (f : OnePoint ℂ → OnePoint ℂ) : Prop :=
  ∀ c : OnePoint ℂ, IsCriticalPt f c →
    ∃ p : ℕ, ∃ z : OnePoint ℂ,
      IsAttractingPeriodicPt f p z ∧
      Tendsto (fun k => f^[p * k] c) atTop (𝓝 z)

/-- A degree-`d` rational map parameter `p` is *hyperbolic* if it lies in `ratMapSet d` and its
associated rational map `evalRatMap p` is hyperbolic. -/
def IsHyperbolicRatMap {d : ℕ} (p : RatMapParam d) : Prop :=
  p ∈ ratMapSet d ∧ IsHyperbolic (evalRatMap p)

/-! ### Polynomial and quadratic families -/

/-- The coefficient vector of the constant polynomial `1` of degree at most `d`. -/
def constOneCoeff (d : ℕ) : Fin (d + 1) → ℂ :=
  fun k => if k.val = 0 then 1 else 0

/-- Embed a complex polynomial of degree at most `d` as a rational map `P / 1`. -/
def polyToRatParam {d : ℕ} (a : Fin (d + 1) → ℂ) : RatMapParam d :=
  (a, constOneCoeff d)

/-- Complex polynomials of exact degree `d`, parametrized by coefficient vectors with nonzero
leading coefficient. -/
def polySet (d : ℕ) : Set (Fin (d + 1) → ℂ) :=
  {a | a (Fin.last d) ≠ 0}

/-- The quadratic polynomial `z ↦ z ^ 2 + c` as a degree-`2` rational map parameter. -/
def quadraticParam (c : ℂ) : RatMapParam 2 :=
  polyToRatParam ![c, 0, 1]

/-- Embed a real polynomial coefficient vector into `Fin (d + 1) → ℂ`. -/
def realToComplexCoeff {d : ℕ} (a : Fin (d + 1) → ℝ) : Fin (d + 1) → ℂ :=
  fun k => (a k : ℂ)

/-- Real polynomials of exact degree `d` whose finite critical points are all real. -/
def realPolyAllRealCrit (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {a | a (Fin.last d) ≠ 0 ∧
    ∀ z : ℂ, (Polynomial.derivative (coeffToPoly (realToComplexCoeff a))).eval z = 0 →
      z.im = 0}

/-! ### Main conjectures and solved variants -/

/--
**Fatou's conjecture (density of hyperbolicity for rational maps).**
For every degree $d \ge 2$, the hyperbolic rational maps are dense in the space of rational maps
of degree $d$ on the Riemann sphere $\widehat{\mathbb{C}}$.
-/
@[category research open, AMS 30 37]
theorem fatou_conjecture (d : ℕ) (hd : 2 ≤ d) :
    ratMapSet d ⊆ closure {p ∈ ratMapSet d | IsHyperbolicRatMap p} := by
  sorry

/--
**Fatou's conjecture for complex polynomials.**
For every degree $d \ge 2$, the hyperbolic complex polynomials of degree $d$ are dense in the
space of all complex polynomials of degree $d$.
-/
@[category research open, AMS 30 37]
theorem polynomial_fatou_conjecture (d : ℕ) (hd : 2 ≤ d) :
    polySet d ⊆ closure {a ∈ polySet d | IsHyperbolicRatMap (polyToRatParam a)} := by
  sorry

/--
**Fatou's conjecture for the complex quadratic family.**
The set of parameters $c \in \mathbb{C}$ for which $z \mapsto z^2 + c$ is hyperbolic is dense
in $\mathbb{C}$.
-/
@[category research open, AMS 30 37]
theorem quadratic_fatou_conjecture :
    Dense {c : ℂ | IsHyperbolicRatMap (quadraticParam c)} := by
  sorry

/--
**The real Fatou conjecture for quadratic polynomials** (Graczyk–Świątek 1997, Lyubich 1997).
The set of real parameters $c \in \mathbb{R}$ for which $z \mapsto z^2 + c$ is hyperbolic is
dense in $\mathbb{R}$.
-/
@[category research solved, AMS 30 37]
theorem real_quadratic_fatou_conjecture :
    Dense {c : ℝ | IsHyperbolicRatMap (quadraticParam (c : ℂ))} := by
  sorry

/--
**Density of hyperbolicity for real polynomials with all critical points real**
(Kozlovski–Shen–van Strien 2007).
For every degree $d \ge 2$, hyperbolic polynomials are dense in the space of real polynomials of
degree $d$ whose finite critical points are all real.
-/
@[category research solved, AMS 30 37]
theorem real_polynomial_fatou_conjecture (d : ℕ) (hd : 2 ≤ d) :
    realPolyAllRealCrit d ⊆
      closure {a ∈ realPolyAllRealCrit d |
        IsHyperbolicRatMap (polyToRatParam (realToComplexCoeff a))} := by
  sorry

/-! ### API lemmas and sanity checks -/

@[category API, AMS 30 37]
theorem coeffToPoly_coeff {d : ℕ} (c : Fin (d + 1) → ℂ) (k : ℕ) :
    (coeffToPoly c).coeff k = if h : k < d + 1 then c ⟨k, h⟩ else 0 := by
  rw [coeffToPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro j _ hj
      have hne : k ≠ j.val := fun heq => hj (Fin.ext heq.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · apply Finset.sum_eq_zero
    intro j _
    have hne : k ≠ j.val := fun heq => h (heq ▸ j.isLt)
    simp [hne]

@[category API, AMS 30 37]
theorem coeffToPoly_natDegree_le {d : ℕ} (c : Fin (d + 1) → ℂ) :
    (coeffToPoly c).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeffToPoly_coeff]
  have hnot : ¬ k < d + 1 := by omega
  simp [hnot]

@[category API, AMS 30 37]
theorem coeffToPoly_natDegree_eq {d : ℕ} (c : Fin (d + 1) → ℂ) (hc : c (Fin.last d) ≠ 0) :
    (coeffToPoly c).natDegree = d := by
  apply le_antisymm (coeffToPoly_natDegree_le c)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [coeffToPoly_coeff]
  simpa [Fin.last] using hc

@[category API, AMS 30 37]
theorem coeffToPoly_constOne (d : ℕ) : coeffToPoly (constOneCoeff d) = 1 := by
  ext k
  rw [coeffToPoly_coeff, Polynomial.coeff_one]
  split_ifs <;> simp_all [constOneCoeff]

@[category API, AMS 30 37]
theorem polyToRatParam_mem_ratMapSet {d : ℕ} (a : Fin (d + 1) → ℂ) (ha : a (Fin.last d) ≠ 0) :
    polyToRatParam a ∈ ratMapSet d := by
  refine ⟨?_, ?_⟩
  · simp only [polyToRatParam, coeffToPoly_constOne]
    exact isCoprime_one_right
  · simp [polyToRatParam, coeffToPoly_constOne, coeffToPoly_natDegree_eq a ha]

@[category API, AMS 30 37]
theorem evalRatMap_polyToRatParam_some {d : ℕ} (a : Fin (d + 1) → ℂ) (z : ℂ) :
    evalRatMap (polyToRatParam a) (OnePoint.some z) =
      OnePoint.some ((coeffToPoly a).eval z) := by
  simp [evalRatMap, polyToRatParam, coeffToPoly_constOne]

@[category API, AMS 30 37]
theorem evalRatMap_polyToRatParam_infty {d : ℕ} (hd : 1 ≤ d) (a : Fin (d + 1) → ℂ) :
    evalRatMap (polyToRatParam a) OnePoint.infty = OnePoint.infty := by
  have hd0 : d ≠ 0 := by omega
  simp [evalRatMap, polyToRatParam, constOneCoeff, hd0]

@[category API, AMS 30 37]
theorem evalRatMap_scale {d : ℕ} (p : RatMapParam d) {c : ℂ} (hc : c ≠ 0) :
    evalRatMap (fun k => c * p.1 k, fun k => c * p.2 k) = evalRatMap p := by
  have hpoly : ∀ f : Fin (d + 1) → ℂ,
      coeffToPoly (fun k => c * f k) = Polynomial.C c * coeffToPoly f := by
    intro f
    simp only [coeffToPoly, Finset.mul_sum, map_mul, mul_assoc]
  ext z
  cases z with
  | infty =>
    simp only [evalRatMap, mul_eq_zero, hc, false_or]
    split_ifs with hb
    · rfl
    · rw [mul_div_mul_left _ _ hc]
  | coe w =>
    simp only [evalRatMap, hpoly, Polynomial.eval_mul, Polynomial.eval_C,
      mul_eq_zero, hc, false_or]
    split_ifs with hq
    · rfl
    · rw [mul_div_mul_left _ _ hc]

@[category API, AMS 30 37]
theorem localChartRep_zero (f : OnePoint ℂ → OnePoint ℂ) (z₀ : OnePoint ℂ) :
    localChartRep f z₀ 0 = 0 := by
  have h0 : toLocalChart z₀ 0 = z₀ := by
    cases z₀ <;> simp [toLocalChart]
  simp only [localChartRep, h0]
  cases f z₀ <;> simp [fromLocalChart]

@[category test, AMS 30 37]
theorem not_isAttractingPeriodicPt_zero (f : OnePoint ℂ → OnePoint ℂ) (z : OnePoint ℂ) :
    ¬ IsAttractingPeriodicPt f 0 z := by
  simp [IsAttractingPeriodicPt]

/-- The power map `z ↦ z ^ d` as a degree-`d` rational map parameter. -/
def powerParam (d : ℕ) : RatMapParam d :=
  polyToRatParam (fun k => if k = Fin.last d then 1 else 0)

@[category API, AMS 30 37]
theorem evalRatMap_powerParam_some (d : ℕ) (z : ℂ) :
    evalRatMap (powerParam d) (OnePoint.some z) = OnePoint.some (z ^ d) := by
  rw [powerParam, evalRatMap_polyToRatParam_some]
  congr 1
  rw [coeffToPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.sum_eq_single (Fin.last d)]
  · simp [Fin.last]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

@[category API, AMS 30 37]
theorem evalRatMap_powerParam_infty {d : ℕ} (hd : 1 ≤ d) :
    evalRatMap (powerParam d) OnePoint.infty = OnePoint.infty :=
  evalRatMap_polyToRatParam_infty hd _

/-- For `d ≥ 2`, the critical points of `z ↦ z ^ d` on `OnePoint ℂ` are precisely `0` and `∞`. -/
@[category test, AMS 30 37]
theorem isCriticalPt_powerParam_iff {d : ℕ} (hd : 2 ≤ d) (z : OnePoint ℂ) :
    IsCriticalPt (evalRatMap (powerParam d)) z ↔ z = OnePoint.some 0 ∨ z = OnePoint.infty := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : d ≠ 0 := by omega
  have hsub : d - 1 ≠ 0 := by omega
  cases z with
  | infty =>
    have hrep : localChartRep (evalRatMap (powerParam d)) OnePoint.infty = fun t => t ^ d := by
      ext t
      simp only [localChartRep, evalRatMap_powerParam_infty hd1, toLocalChart]
      by_cases ht : t = 0
      · subst ht
        simp [evalRatMap_powerParam_infty hd1, fromLocalChart, zero_pow hd0]
      · simp [ht, evalRatMap_powerParam_some, fromLocalChart]
    simp only [IsCriticalPt, hrep, or_true, iff_true]
    refine ⟨differentiableAt_pow d, ?_⟩
    rw [deriv_pow_field d, zero_pow hsub, mul_zero]
  | coe a =>
    have hrep : localChartRep (evalRatMap (powerParam d)) (OnePoint.some a) =
        fun t => (a + t) ^ d - a ^ d := by
      ext t
      simp [localChartRep, toLocalChart, evalRatMap_powerParam_some, fromLocalChart]
    have hhd : HasDerivAt (fun t : ℂ => (a + t) ^ d - a ^ d) ((d : ℂ) * a ^ (d - 1)) 0 := by
      have h1 : HasDerivAt (fun t : ℂ => a + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_add a
      have h2 := h1.pow d
      simpa using h2.sub_const (a ^ d)
    simp only [IsCriticalPt, hrep]
    constructor
    · rintro ⟨_, hderiv⟩
      rw [hhd.deriv] at hderiv
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      have hpow : a ^ (d - 1) = 0 := (mul_eq_zero.mp hderiv).resolve_left hdC
      have ha0 : a = 0 := eq_zero_of_pow_eq_zero hpow
      exact Or.inl (congrArg OnePoint.some ha0)
    · rintro (h | h)
      · cases h
        refine ⟨hhd.differentiableAt, ?_⟩
        rw [hhd.deriv, zero_pow hsub, mul_zero]
      · cases h

/-- For every `d ≥ 2`, the power map `z ↦ z ^ d` is hyperbolic: its critical points `0` and `∞`
are both superattracting fixed points. -/
@[category test, AMS 30 37]
theorem isHyperbolicRatMap_powerParam {d : ℕ} (hd : 2 ≤ d) :
    IsHyperbolicRatMap (powerParam d) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : d ≠ 0 := by omega
  refine ⟨polyToRatParam_mem_ratMapSet _ (by simp), ?_⟩
  intro c hc
  rw [isCriticalPt_powerParam_iff hd] at hc
  rcases hc with rfl | rfl
  · refine ⟨1, OnePoint.some 0, ⟨by omega, ?_, ?_, ?_⟩, ?_⟩
    · simp [Function.IsPeriodicPt, Function.IsFixedPt, evalRatMap_powerParam_some, zero_pow hd0]
    · have h0 : IsCriticalPt (evalRatMap (powerParam d)) (OnePoint.some 0) :=
        (isCriticalPt_powerParam_iff hd _).mpr (Or.inl rfl)
      simpa using h0.1
    · have h0 : IsCriticalPt (evalRatMap (powerParam d)) (OnePoint.some 0) :=
        (isCriticalPt_powerParam_iff hd _).mpr (Or.inl rfl)
      simp [h0.2]
    · have hfix : Function.IsFixedPt (evalRatMap (powerParam d)) (OnePoint.some 0) := by
        simp [Function.IsFixedPt, evalRatMap_powerParam_some, zero_pow hd0]
      have hiter : ∀ k, (evalRatMap (powerParam d))^[1 * k] (OnePoint.some 0) =
          OnePoint.some 0 := fun k => by rw [one_mul]; exact hfix.iterate k
      simp_rw [hiter]
      exact tendsto_const_nhds
  · refine ⟨1, OnePoint.infty, ⟨by omega, ?_, ?_, ?_⟩, ?_⟩
    · simp [Function.IsPeriodicPt, Function.IsFixedPt, evalRatMap_powerParam_infty hd1]
    · have hinf : IsCriticalPt (evalRatMap (powerParam d)) OnePoint.infty :=
        (isCriticalPt_powerParam_iff hd _).mpr (Or.inr rfl)
      simpa using hinf.1
    · have hinf : IsCriticalPt (evalRatMap (powerParam d)) OnePoint.infty :=
        (isCriticalPt_powerParam_iff hd _).mpr (Or.inr rfl)
      simp [hinf.2]
    · have hfix : Function.IsFixedPt (evalRatMap (powerParam d)) OnePoint.infty :=
        evalRatMap_powerParam_infty hd1
      have hiter : ∀ k, (evalRatMap (powerParam d))^[1 * k] OnePoint.infty =
          OnePoint.infty := fun k => by rw [one_mul]; exact hfix.iterate k
      simp_rw [hiter]
      exact tendsto_const_nhds

@[category API, AMS 30 37]
theorem evalRatMap_quadraticParam_some (c z : ℂ) :
    evalRatMap (quadraticParam c) (OnePoint.some z) = OnePoint.some (z ^ 2 + c) := by
  rw [quadraticParam, evalRatMap_polyToRatParam_some]
  congr 1
  simp [coeffToPoly, Fin.sum_univ_three]
  ring

@[category API, AMS 30 37]
theorem evalRatMap_quadraticParam_infty (c : ℂ) :
    evalRatMap (quadraticParam c) OnePoint.infty = OnePoint.infty :=
  evalRatMap_polyToRatParam_infty (by omega) _

/-- The critical points of `z ↦ z ^ 2 + c` on `OnePoint ℂ` are precisely `0` and `∞`. -/
@[category API, AMS 30 37]
theorem isCriticalPt_quadraticParam_iff (c : ℂ) (z : OnePoint ℂ) :
    IsCriticalPt (evalRatMap (quadraticParam c)) z ↔
      z = OnePoint.some 0 ∨ z = OnePoint.infty := by
  cases z with
  | infty =>
    have hrep : localChartRep (evalRatMap (quadraticParam c)) OnePoint.infty =
        fun t => t ^ 2 / (1 + c * t ^ 2) := by
      ext t
      simp only [localChartRep, evalRatMap_quadraticParam_infty, toLocalChart]
      by_cases ht : t = 0
      · subst ht; simp [evalRatMap_quadraticParam_infty, fromLocalChart]
      · simp only [ht, ↓reduceIte, evalRatMap_quadraticParam_some, fromLocalChart]
        have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
        field_simp [ht, ht2]
    have hhd : HasDerivAt (fun t : ℂ => t ^ 2 / (1 + c * t ^ 2)) 0 0 := by
      have hnum : HasDerivAt (fun t : ℂ => t ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℂ))
      have hden : HasDerivAt (fun t : ℂ => 1 + c * t ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℂ)).const_mul c).const_add 1
      have hdiv := hnum.div hden (by norm_num)
      simpa [Pi.div_def] using hdiv
    simp only [IsCriticalPt, hrep, or_true, iff_true]
    exact ⟨hhd.differentiableAt, hhd.deriv⟩
  | coe a =>
    have hrep : localChartRep (evalRatMap (quadraticParam c)) (OnePoint.some a) =
        fun t => (a + t) ^ 2 - a ^ 2 := by
      ext t
      simp [localChartRep, toLocalChart, evalRatMap_quadraticParam_some, fromLocalChart]
    have hhd : HasDerivAt (fun t : ℂ => (a + t) ^ 2 - a ^ 2) (2 * a) 0 := by
      have h1 : HasDerivAt (fun t : ℂ => a + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_add a
      simpa using (h1.pow 2).sub_const (a ^ 2)
    simp only [IsCriticalPt, hrep]
    constructor
    · rintro ⟨_, hderiv⟩
      rw [hhd.deriv] at hderiv
      have ha0 : a = 0 := (mul_eq_zero.mp hderiv).resolve_left two_ne_zero
      exact Or.inl (congrArg OnePoint.some ha0)
    · rintro (h | h)
      · cases h
        exact ⟨hhd.differentiableAt, by rw [hhd.deriv]; simp⟩
      · cases h

/-- The basilica map `z ↦ z ^ 2 - 1` is hyperbolic: `0` lies on the superattracting `2`-cycle
`{0, -1}` and `∞` is a superattracting fixed point. -/
@[category test, AMS 30 37]
theorem isHyperbolicRatMap_quadratic_neg_one :
    IsHyperbolicRatMap (quadraticParam (-1)) := by
  refine ⟨polyToRatParam_mem_ratMapSet _ (by simp [Fin.last]), ?_⟩
  intro c hc
  rw [isCriticalPt_quadraticParam_iff] at hc
  rcases hc with rfl | rfl
  · have hstep : ∀ z : ℂ, (evalRatMap (quadraticParam (-1)))^[2] (OnePoint.some z) =
        OnePoint.some ((z ^ 2 - 1) ^ 2 - 1) := by
      intro z
      simp [Function.iterate_succ_apply', evalRatMap_quadraticParam_some, sub_eq_add_neg]
    have hper : Function.IsPeriodicPt (evalRatMap (quadraticParam (-1))) 2 (OnePoint.some 0) := by
      simp [Function.IsPeriodicPt, Function.IsFixedPt, hstep]
    have hrep : localChartRep (evalRatMap (quadraticParam (-1)))^[2] (OnePoint.some 0) =
        fun t => (t ^ 2 - 1) ^ 2 - 1 := by
      ext t
      simp [localChartRep, toLocalChart, hper.eq, hstep, fromLocalChart]
    have hhd : HasDerivAt (fun t : ℂ => (t ^ 2 - 1) ^ 2 - 1) 0 0 := by
      have h1 : HasDerivAt (fun t : ℂ => t ^ 2 - 1) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℂ)).sub_const 1
      simpa using (h1.pow 2).sub_const 1
    refine ⟨2, OnePoint.some 0, ⟨by omega, hper, ?_, ?_⟩, ?_⟩
    · rw [hrep]; exact hhd.differentiableAt
    · rw [hrep, hhd.deriv]; simp
    · have hiter : ∀ k, (evalRatMap (quadraticParam (-1)))^[2 * k] (OnePoint.some 0) =
          OnePoint.some 0 := fun k => by
        rw [mul_comm, Function.iterate_mul]
        exact hper.iterate k
      simp_rw [hiter]
      exact tendsto_const_nhds
  · have hinf : IsCriticalPt (evalRatMap (quadraticParam (-1))) OnePoint.infty :=
      (isCriticalPt_quadraticParam_iff _ _).mpr (Or.inr rfl)
    refine ⟨1, OnePoint.infty, ⟨by omega, ?_, by simpa using hinf.1, ?_⟩, ?_⟩
    · simp [Function.IsPeriodicPt, Function.IsFixedPt, evalRatMap_quadraticParam_infty]
    · simp [hinf.2]
    · have hfix : Function.IsFixedPt (evalRatMap (quadraticParam (-1))) OnePoint.infty :=
        evalRatMap_quadraticParam_infty (-1)
      have hiter : ∀ k, (evalRatMap (quadraticParam (-1)))^[1 * k] OnePoint.infty =
          OnePoint.infty := fun k => by rw [one_mul]; exact hfix.iterate k
      simp_rw [hiter]
      exact tendsto_const_nhds

/-- The Chebyshev polynomial `z ↦ z ^ 2 - 2` is not hyperbolic: its critical point `0` maps in
two steps to the repelling fixed point `2` (multiplier `4`). -/
@[category test, AMS 30 37]
theorem not_isHyperbolicRatMap_quadratic_neg_two :
    ¬ IsHyperbolicRatMap (quadraticParam (-2)) := by
  rintro ⟨_, hhyp⟩
  obtain ⟨p, z, ⟨hp, hper, hdiff, hnorm⟩, htend⟩ :=
    hhyp (OnePoint.some 0) ((isCriticalPt_quadraticParam_iff (-2) _).mpr (Or.inl rfl))
  let f := evalRatMap (quadraticParam (-2))
  have hf2 : f (OnePoint.some 2) = OnePoint.some 2 := by
    simp only [f, evalRatMap_quadraticParam_some]; norm_num
  have hfix2 : Function.IsFixedPt f (OnePoint.some 2) := hf2
  have horb : ∀ n, 2 ≤ n → f^[n] (OnePoint.some 0) = OnePoint.some 2 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [Function.iterate_add_apply]
    have h2 : f^[2] (OnePoint.some 0) = OnePoint.some 2 := by
      simp only [f, Function.iterate_succ_apply', Function.iterate_zero, id_eq,
        evalRatMap_quadraticParam_some]
      norm_num
    rw [h2]
    exact hfix2.iterate m
  have hev : (fun k => f^[p * k] (OnePoint.some 0)) =ᶠ[atTop] fun _ => OnePoint.some 2 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    exact horb (p * k) (by nlinarith)
  have hz : z = OnePoint.some 2 :=
    tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)
  subst hz
  have hderiv : ∀ m : ℕ,
      HasDerivAt (localChartRep f^[m] (OnePoint.some 2)) ((4 : ℂ) ^ m) 0 := by
    intro m
    induction m with
    | zero =>
      have hrep : localChartRep f^[0] (OnePoint.some 2) = id := by
        ext t; simp [localChartRep, toLocalChart, fromLocalChart]
      rw [hrep, pow_zero]
      exact hasDerivAt_id 0
    | succ m ih =>
      have hstep : localChartRep f^[m + 1] (OnePoint.some 2) =
          fun t => (localChartRep f^[m] (OnePoint.some 2) t + 2) ^ 2 - 4 := by
        ext t
        have hm : f^[m] (OnePoint.some 2) = OnePoint.some 2 := hfix2.iterate m
        have hm1 : f^[m + 1] (OnePoint.some 2) = OnePoint.some 2 := hfix2.iterate (m + 1)
        have hsome : ∀ n (w : ℂ), ∃ u : ℂ, f^[n] (OnePoint.some w) = OnePoint.some u := by
          intro n
          induction n with
          | zero => intro w; exact ⟨w, rfl⟩
          | succ n ihn =>
            intro w
            obtain ⟨u, hu⟩ := ihn w
            refine ⟨u ^ 2 + (-2), ?_⟩
            rw [Function.iterate_succ_apply', hu]
            exact evalRatMap_quadraticParam_some (-2) u
        obtain ⟨u, hu⟩ := hsome m (2 + t)
        simp only [localChartRep, toLocalChart, hm, hm1, Function.iterate_succ_apply', hu, f,
          evalRatMap_quadraticParam_some, fromLocalChart]
        ring
      rw [hstep]
      have h1 : HasDerivAt (fun t => localChartRep f^[m] (OnePoint.some 2) t + 2)
          ((4 : ℂ) ^ m) 0 := ih.add_const 2
      have h0 : localChartRep f^[m] (OnePoint.some 2) 0 = 0 := localChartRep_zero _ _
      have h2 := (h1.pow 2).sub_const 4
      rw [h0] at h2
      convert h2 using 1
      ring
  rw [(hderiv p).deriv] at hnorm
  have h4 : (1 : ℝ) ≤ ‖(4 : ℂ) ^ p‖ := by
    rw [norm_pow]
    have : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [this]
    exact one_le_pow₀ (by norm_num)
  linarith

/-- The non-polynomial rational map `z ↦ 1 / z ^ 2` as a degree-`2` rational map parameter. -/
def invSqParam : RatMapParam 2 :=
  (![1, 0, 0], ![0, 0, 1])

@[category API, AMS 30 37]
theorem evalRatMap_invSqParam_some (z : ℂ) :
    evalRatMap invSqParam (OnePoint.some z) =
      if z = 0 then OnePoint.infty else OnePoint.some (z ^ 2)⁻¹ := by
  have hp : coeffToPoly (![1, 0, 0] : Fin 3 → ℂ) = 1 := by
    simp [coeffToPoly, Fin.sum_univ_three]
  have hq : coeffToPoly (![0, 0, 1] : Fin 3 → ℂ) = Polynomial.X ^ 2 := by
    simp [coeffToPoly, Fin.sum_univ_three]
  simp [evalRatMap, invSqParam, hp, hq]

@[category API, AMS 30 37]
theorem evalRatMap_invSqParam_infty :
    evalRatMap invSqParam OnePoint.infty = OnePoint.some 0 := by
  simp [evalRatMap, invSqParam, Fin.last]

/-- The rational map `z ↦ 1 / z ^ 2` is hyperbolic: its critical points are the double pole `0`
and the double zero `∞`, which form a superattracting `2`-cycle `{0, ∞}`. -/
@[category test, AMS 30 37]
theorem isHyperbolicRatMap_invSqParam : IsHyperbolicRatMap invSqParam := by
  have hp : coeffToPoly (![1, 0, 0] : Fin 3 → ℂ) = 1 := by
    simp [coeffToPoly, Fin.sum_univ_three]
  have hq : coeffToPoly (![0, 0, 1] : Fin 3 → ℂ) = Polynomial.X ^ 2 := by
    simp [coeffToPoly, Fin.sum_univ_three]
  have hmem : invSqParam ∈ ratMapSet 2 := by
    refine ⟨?_, ?_⟩
    · simp only [invSqParam, hp, hq]
      exact isCoprime_one_left
    · simp [invSqParam, hp, hq]
  refine ⟨hmem, ?_⟩
  let f := evalRatMap invSqParam
  have hf2_some : ∀ w : ℂ, f^[2] (OnePoint.some w) = OnePoint.some (w ^ 4) := by
    intro w
    simp only [f, Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      evalRatMap_invSqParam_some]
    by_cases hw : w = 0
    · subst hw; simp [evalRatMap_invSqParam_infty]
    · have hw2 : (w ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hw)
      simp only [hw, ↓reduceIte, evalRatMap_invSqParam_some, hw2]
      congr 1
      field_simp [hw]
  have hf2_infty : f^[2] OnePoint.infty = OnePoint.infty := by
    simp [f, Function.iterate_succ_apply', evalRatMap_invSqParam_infty, evalRatMap_invSqParam_some]
  have hhd4 : HasDerivAt (fun t : ℂ => t ^ 4) 0 0 := by
    simpa using hasDerivAt_pow 4 (0 : ℂ)
  intro c hc
  cases c with
  | infty =>
    have hrep : localChartRep f^[2] OnePoint.infty = fun t => t ^ 4 := by
      ext t
      simp only [localChartRep, hf2_infty, toLocalChart]
      by_cases ht : t = 0
      · subst ht; simp [hf2_infty, fromLocalChart]
      · simp [ht, hf2_some, fromLocalChart]
    have hper : Function.IsPeriodicPt f 2 OnePoint.infty := hf2_infty
    refine ⟨2, OnePoint.infty, ⟨by omega, hper, ?_, ?_⟩, ?_⟩
    · rw [hrep]; exact hhd4.differentiableAt
    · rw [hrep, hhd4.deriv]; norm_num
    · have hiter : ∀ k, (evalRatMap invSqParam)^[2 * k] OnePoint.infty = OnePoint.infty :=
        fun k => by rw [mul_comm, Function.iterate_mul]; exact hper.iterate k
      simp_rw [hiter]
      exact tendsto_const_nhds
  | coe a =>
    by_cases ha : a = 0
    · subst ha
      have hper : Function.IsPeriodicPt f 2 (OnePoint.some 0) := by
        simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hf2_some 0
      have hrep : localChartRep f^[2] (OnePoint.some 0) = fun t => t ^ 4 := by
        ext t
        simp [localChartRep, toLocalChart, hper.eq, hf2_some, fromLocalChart]
      refine ⟨2, OnePoint.some 0, ⟨by omega, hper, ?_, ?_⟩, ?_⟩
      · rw [hrep]; exact hhd4.differentiableAt
      · rw [hrep, hhd4.deriv]; norm_num
      · have hiter : ∀ k, (evalRatMap invSqParam)^[2 * k] (OnePoint.some 0) =
            OnePoint.some 0 := fun k => by
          rw [mul_comm, Function.iterate_mul]; exact hper.iterate k
        simp_rw [hiter]
        exact tendsto_const_nhds
    · exfalso
      have hrep : localChartRep f (OnePoint.some a) =ᶠ[𝓝 0]
          fun t => ((a + t) ^ 2)⁻¹ - (a ^ 2)⁻¹ := by
        have hopen : IsOpen {t : ℂ | a + t ≠ 0} :=
          isOpen_ne.preimage (continuous_const.add continuous_id)
        filter_upwards [hopen.mem_nhds (by simpa using ha)] with t ht
        simp [localChartRep, toLocalChart, f, evalRatMap_invSqParam_some, ha, ht, fromLocalChart]
      have hhd : HasDerivAt (fun t : ℂ => ((a + t) ^ 2)⁻¹ - (a ^ 2)⁻¹)
          (-(2 * a) / (a ^ 2) ^ 2) 0 := by
        have h1 : HasDerivAt (fun t : ℂ => a + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_add a
        have h2 : HasDerivAt (fun t : ℂ => (a + t) ^ 2) (2 * a) 0 := by
          simpa [Pi.pow_def] using h1.pow 2
        have h3 := (h2.inv (by simpa using pow_ne_zero 2 ha)).sub_const (a ^ 2)⁻¹
        simpa [Pi.inv_def] using h3
      have hd0 : deriv (localChartRep (evalRatMap invSqParam) (OnePoint.some a)) 0 =
          -(2 * a) / (a ^ 2) ^ 2 := by
        rw [show evalRatMap invSqParam = f from rfl, hrep.deriv_eq, hhd.deriv]
      have hne : -(2 * a) / (a ^ 2) ^ 2 ≠ 0 := by
        apply div_ne_zero
        · exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero ha)
        · exact pow_ne_zero 2 (pow_ne_zero 2 ha)
      exact hne (hd0.symm.trans hc.2)

end FatouConjecture
