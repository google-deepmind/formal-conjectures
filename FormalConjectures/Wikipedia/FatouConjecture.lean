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
Strien (2007). (Unrefereed December 2026 preprints,
[hexagon:2612.05773v2](https://hexagonmath.org/2612.05773v2) and
[hexagon:2612.07518v1](https://hexagonmath.org/2612.07518v1), claim an AI-assisted proof of
Fatou's conjecture for degree $d \ge 2$ rational maps; the complex conjectures below are retained
as open pending independent verification and maintainer review.)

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
  sorry

/-- For every `d ≥ 2`, the power map `z ↦ z ^ d` is hyperbolic: its critical points `0` and `∞`
are both superattracting fixed points. -/
@[category test, AMS 30 37]
theorem isHyperbolicRatMap_powerParam {d : ℕ} (hd : 2 ≤ d) :
    IsHyperbolicRatMap (powerParam d) := by
  sorry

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
  sorry

/-- The basilica map `z ↦ z ^ 2 - 1` is hyperbolic: `0` lies on the superattracting `2`-cycle
`{0, -1}` and `∞` is a superattracting fixed point. -/
@[category test, AMS 30 37]
theorem isHyperbolicRatMap_quadratic_neg_one :
    IsHyperbolicRatMap (quadraticParam (-1)) := by
  sorry

/-- The Chebyshev polynomial `z ↦ z ^ 2 - 2` is not hyperbolic: its critical point `0` maps in
two steps to the repelling fixed point `2` (multiplier `4`). -/
@[category test, AMS 30 37]
theorem not_isHyperbolicRatMap_quadratic_neg_two :
    ¬ IsHyperbolicRatMap (quadraticParam (-2)) := by
  sorry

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
  sorry

end FatouConjecture
