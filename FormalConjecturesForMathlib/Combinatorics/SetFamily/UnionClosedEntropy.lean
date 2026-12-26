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

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Entropy Lower Bound for Frankl's Union-Closed Sets Conjecture ($C_{6a} > 0.38272$)

This file establishes the unconditional bound
$$C_{6a} \ge \frac{6201}{16201} \approx 0.38275415 > 0.38272$$
for Frankl's union-closed sets conjecture (Tao's Optimization Constant 6a), improving on Liu's
bound $0.382709\dots$ (arXiv:2306.08824) and resolving the open question `c6a_lower_bound_improved`.
(See also Costa–Sadhu, arXiv:2610.02295, which studies the related optimal two-way mixture
threshold $\approx 0.382885$.)

## Proof Architecture

We introduce a parameter-free cubic conditionally i.i.d. sequential coupling with perturbation
function $f(u) = u^2(1 - u)$ and union-zero kernel
$$K(u, v) = u v + f(u) f(v) = u v + u^2(1-u) v^2(1-v)$$
on $[0, 1]^2$, mixed with the independent coupling ($f \equiv 0$) at weights $(41/50, 9/50)$:

1. **Global log-supermodularity (Section 2):** The cubic kernel satisfies
   $\partial_u \partial_v \log h(K(u, v)) \le 0$ everywhere on $(0, 1)^2$, proved via an exact
   algebraic polynomial bound $(1 + \tfrac{3}{2} K) K_u K_v \ge K K_{uv}$ combined with a single
   1D inequality on $h(K)$. By 1D Mean Value Theorem,
   $$h(K(u, v)) \ge \sqrt{h(K(u, u)) \, h(K(v, v))} \qquad \forall u, v \in [0, 1].$$
2. **Mixed entropy inequality (Section 3):** For all $u, v \in [0, 1]$,
   $$\frac{41}{50} h(uv) + \frac{9}{50} \sqrt{h(K(u,u))\,h(K(v,v))}
     \ge \frac{16201}{20000} \bigl(v\,h(u) + u\,h(v)\bigr),$$
   established analytically on three boundary strips and by a finite pure-`Nat` fixed-point
   certificate checked directly in Lean's kernel on the compact interior.
3. **Sequential conditionally i.i.d. induction (Section 4):** For any union-closed family
   $A \ne \{\emptyset\}$ of finite sets with $|A| \ge 2$ and maximum element frequency $p$,
   combining the chain rule, data-processing inequality, and Cauchy–Schwarz across the latent
   sign vector $w \in \{\mathrm{false}, \mathrm{true}\}^n$ yields
   $$\log |A| \ge \frac{16201}{10000}(1 - p) \log |A|,$$
   forcing $p \ge 1 - 10000/16201 = 6201/16201 > 0.38272$.
-/

@[expose] public section

open Finset

namespace UnionClosedEntropy

/- ### Section 1: Core Functions and Pure-`Nat` Verified Interval Arithmetic -/

section CoreDefs

/-- Scalar entropy summand $\eta(x) = -x \log x$ for $x > 0$, and $0$ for $x \le 0$. -/
noncomputable def eta (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else -x * Real.log x

/-- Binary Shannon entropy in nats: $h(x) = \eta(x) + \eta(1 - x)$. -/
noncomputable def binEnt (x : ℝ) : ℝ :=
  eta x + eta (1 - x)

/-- Log-parameterized ratio $g(a) = e^a h(e^{-a})$. -/
noncomputable def gFun (a : ℝ) : ℝ :=
  Real.exp a * binEnt (Real.exp (-a))

/-- Parameter-free cubic perturbation $f(u) = u^2 (1 - u)$. -/
def fCub (u : ℝ) : ℝ :=
  u ^ 2 * (1 - u)

/-- Union-zero kernel $K(u, v) = u v + f(u) f(v)$ for the cubic conditionally i.i.d. coupling. -/
def Kcub (u v : ℝ) : ℝ :=
  u * v + fCub u * fCub v

lemma eta_of_nonpos {x : ℝ} (hx : x ≤ 0) : eta x = 0 := by
  simp [eta, hx]

lemma eta_zero : eta 0 = 0 := eta_of_nonpos le_rfl

lemma eta_one : eta 1 = 0 := by
  simp [eta]

lemma eta_of_pos {x : ℝ} (hx : 0 < x) : eta x = -x * Real.log x := by
  simp [eta, not_le.mpr hx]

lemma eta_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ eta x := by
  by_cases h : x ≤ 0
  · rw [eta_of_nonpos h]
  · push Not at h
    rw [eta_of_pos h]
    have hlog : Real.log x ≤ 0 := Real.log_nonpos (le_of_lt h) hx1
    nlinarith

lemma eta_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < eta x := by
  rw [eta_of_pos hx0]
  have hlog : Real.log x < 0 := Real.log_neg hx0 hx1
  nlinarith

lemma eta_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    eta (a * b) = a * eta b + b * eta a := by
  by_cases ha0 : a = 0
  · subst ha0; simp [eta_zero]
  by_cases hb0 : b = 0
  · subst hb0; simp [eta_zero]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  rw [eta_of_pos (mul_pos ha' hb'), eta_of_pos ha', eta_of_pos hb',
    Real.log_mul (ne_of_gt ha') (ne_of_gt hb')]
  ring

lemma binEnt_zero : binEnt 0 = 0 := by
  simp [binEnt, eta_zero, eta_one]

lemma binEnt_one : binEnt 1 = 0 := by
  simp [binEnt, eta_zero, eta_one]

lemma binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by
  simp only [binEnt, sub_sub_cancel, add_comm]

lemma binEnt_eq_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    binEnt x = -x * Real.log x - (1 - x) * Real.log (1 - x) := by
  rw [binEnt, eta_of_pos hx0, eta_of_pos (by linarith)]
  ring

lemma binEnt_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binEnt x :=
  add_nonneg (eta_nonneg hx0 hx1) (eta_nonneg (by linarith) (by linarith))

lemma binEnt_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < binEnt x :=
  add_pos (eta_pos hx0 hx1) (eta_pos (by linarith) (by linarith))

lemma hasDerivAt_binEnt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEnt (Real.log ((1 - x) / x)) x := by
  have h1 : HasDerivAt (fun t => -t * Real.log t - (1 - t) * Real.log (1 - t))
      ((-1) * Real.log x + (-x) * x⁻¹ - ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1)))) x := by
    have hlog1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx0)
    have ht1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    have ht2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hlog2 : HasDerivAt (fun t => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log (ne_of_gt (show 0 < 1 - x by linarith))).comp x ht2
    exact (ht1.mul hlog1).sub (ht2.mul hlog2)
  have hval : (-1) * Real.log x + (-x) * x⁻¹ -
      ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) = Real.log ((1 - x) / x) := by
    rw [Real.log_div (ne_of_gt (by linarith)) (ne_of_gt hx0)]
    have hxne : x ≠ 0 := ne_of_gt hx0
    have h1xne : 1 - x ≠ 0 := ne_of_gt (by linarith)
    field_simp [hxne, h1xne]
    ring
  rw [hval] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
  exact binEnt_eq_of_Ioo ht.1 ht.2

lemma continuousAt_binEnt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : ContinuousAt binEnt x :=
  (hasDerivAt_binEnt hx0 hx1).continuousAt

lemma binEnt_mono_left {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binEnt x ≤ binEnt y := by
  by_cases heq : x = y
  · rw [heq]
  have hlt : x < y := lt_of_le_of_ne hxy heq
  have hcont : ContinuousOn binEnt (Set.Icc x y) := fun t ht =>
    (continuousAt_binEnt (lt_of_lt_of_le hx0 ht.1) (by linarith [ht.2])).continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo x y, HasDerivAt binEnt (Real.log ((1 - t) / t)) t := fun t ht =>
    hasDerivAt_binEnt (lt_trans hx0 ht.1) (by linarith [ht.2])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope binEnt _ hlt hcont hdiff
  have h1c : 1 ≤ (1 - c) / c := by
    rw [le_div_iff₀ (lt_trans hx0 hc.1)]
    linarith [hc.2]
  have hlog : 0 ≤ Real.log ((1 - c) / c) := Real.log_nonneg h1c
  rw [hslope] at hlog
  have hpos : 0 < y - x := sub_pos.mpr hlt
  have hsub : 0 ≤ binEnt y - binEnt x := by
    have := mul_nonneg hlog (le_of_lt hpos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
  linarith

lemma binEnt_anti_right {x y : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    binEnt y ≤ binEnt x := by
  rw [← binEnt_symm x, ← binEnt_symm y]
  exact binEnt_mono_left (by linarith) (by linarith) (by linarith)

lemma binEnt_le_half {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : binEnt x ≤ binEnt (1 / 2) := by
  by_cases h : x ≤ 1 / 2
  · exact binEnt_mono_left hx0 h le_rfl
  · push Not at h
    exact binEnt_anti_right le_rfl (le_of_lt h) hx1

lemma binEnt_min_le {a b x : ℝ} (ha0 : 0 < a) (hab : a ≤ x) (hxb : x ≤ b) (hb1 : b < 1) :
    min (binEnt a) (binEnt b) ≤ binEnt x := by
  by_cases hx : x ≤ 1 / 2
  · exact le_trans (min_le_left _ _) (binEnt_mono_left ha0 hab hx)
  · push Not at hx
    exact le_trans (min_le_right _ _) (binEnt_anti_right (le_of_lt hx) hxb hb1)

lemma binEnt_le_max_of_not_straddle {a b x : ℝ} (ha0 : 0 < a) (hab : a ≤ x) (hxb : x ≤ b)
    (hb1 : b < 1) (hns : b ≤ 1 / 2 ∨ 1 / 2 ≤ a) :
    binEnt x ≤ max (binEnt a) (binEnt b) := by
  rcases hns with hb | ha
  · exact le_trans (binEnt_mono_left (lt_of_lt_of_le ha0 hab) hxb hb) (le_max_right _ _)
  · exact le_trans (binEnt_anti_right ha hab (lt_of_le_of_lt hxb hb1)) (le_max_left _ _)

lemma fCub_nonneg {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ fCub u := by
  unfold fCub; nlinarith [sq_nonneg u]

lemma fCub_le_mul {u : ℝ} (hu0 : 0 ≤ u) (_hu1 : u ≤ 1) : fCub u ≤ u * (1 - u) := by
  unfold fCub
  have : u ^ 2 * (1 - u) - u * (1 - u) = -u * (1 - u) ^ 2 := by ring
  nlinarith [sq_nonneg (1 - u)]

lemma Kcub_symm (u v : ℝ) : Kcub u v = Kcub v u := by
  unfold Kcub; ring

lemma Kcub_zero_left (v : ℝ) : Kcub 0 v = 0 := by
  unfold Kcub fCub; ring

lemma Kcub_one_left (v : ℝ) : Kcub 1 v = v := by
  unfold Kcub fCub; ring

lemma Kcub_pos {u v : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    0 < Kcub u v := by
  unfold Kcub
  have h1 : 0 ≤ fCub u * fCub v :=
    mul_nonneg (fCub_nonneg (le_of_lt hu0) hu1) (fCub_nonneg (le_of_lt hv0) hv1)
  nlinarith

lemma Kcub_lt_one {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    Kcub u v < 1 := by
  unfold Kcub
  have hfu : fCub u ≤ u * (1 - u) := fCub_le_mul (le_of_lt hu0) (le_of_lt hu1)
  have hfv : fCub v ≤ v * (1 - v) := fCub_le_mul (le_of_lt hv0) (le_of_lt hv1)
  have hprod : fCub u * fCub v ≤ (u * (1 - u)) * (v * (1 - v)) :=
    mul_le_mul hfu hfv (fCub_nonneg (le_of_lt hv0) (le_of_lt hv1)) (by nlinarith)
  have huv : u * v ≤ 1 := by nlinarith
  have h1 : (u * (1 - u)) * (v * (1 - v)) ≤ (1 - u) * (1 - v) := by
    have hnn : 0 ≤ (1 - u * v) * (1 - u) * (1 - v) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith [show (1 - u) * (1 - v) - (u * (1 - u)) * (v * (1 - v)) = (1 - u * v) * (1 - u) * (1 - v) by ring]
  have h2 : u * v + (1 - u) * (1 - v) < 1 := by
    have hpos : 0 < u * (1 - v) + v * (1 - u) := add_pos (mul_pos hu0 (by linarith)) (mul_pos hv0 (by linarith))
    linarith [show 1 - (u * v + (1 - u) * (1 - v)) = u * (1 - v) + v * (1 - u) by ring]
  linarith

lemma Kcub_le_one {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Kcub u v ≤ 1 := by
  unfold Kcub
  have hfu : fCub u ≤ u * (1 - u) := fCub_le_mul hu0 hu1
  have hfv : fCub v ≤ v * (1 - v) := fCub_le_mul hv0 hv1
  have hprod : fCub u * fCub v ≤ (u * (1 - u)) * (v * (1 - v)) :=
    mul_le_mul hfu hfv (fCub_nonneg hv0 hv1) (by nlinarith)
  have huv : u * v ≤ 1 := by nlinarith
  have h1 : (u * (1 - u)) * (v * (1 - v)) ≤ (1 - u) * (1 - v) := by
    have hnn : 0 ≤ (1 - u * v) * (1 - u) * (1 - v) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith [show (1 - u) * (1 - v) - (u * (1 - u)) * (v * (1 - v)) = (1 - u * v) * (1 - u) * (1 - v) by ring]
  have h2 : u * v + (1 - u) * (1 - v) ≤ 1 := by
    have hnn : 0 ≤ u * (1 - v) + v * (1 - u) := add_nonneg (mul_nonneg hu0 (by linarith)) (mul_nonneg hv0 (by linarith))
    linarith [show 1 - (u * v + (1 - u) * (1 - v)) = u * (1 - v) + v * (1 - u) by ring]
  linarith

lemma Kcub_diag_mono {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    Kcub u u ≤ Kcub v v := by
  by_cases heq : u = v
  · rw [heq]
  have hlt : u < v := lt_of_le_of_ne huv heq
  have hderiv : ∀ t, HasDerivAt (fun x => Kcub x x)
      (2 * t * (1 + t ^ 2 * (1 - t) * (2 - 3 * t))) t := fun t => by
    have heq' : (fun x => Kcub x x) = fun x => x ^ 2 + (x ^ 2 * (1 - x)) ^ 2 := by
      ext x; unfold Kcub fCub; ring
    rw [heq']
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 * (1 - x)) (2 * t * (1 - t) + t ^ 2 * (-1)) t := by
      have ha : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      exact ha.mul hb
    have h3 : HasDerivAt (fun x : ℝ => (x ^ 2 * (1 - x)) ^ 2)
        (2 * (t ^ 2 * (1 - t)) * (2 * t * (1 - t) + t ^ 2 * (-1))) t := by
      have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * (t ^ 2 * (1 - t))) (t ^ 2 * (1 - t)) := by
        simpa using hasDerivAt_pow 2 (t ^ 2 * (1 - t))
      exact hp.comp t h2
    have hsum := h1.add h3
    have hd_eq : 2 * t + 2 * (t ^ 2 * (1 - t)) * (2 * t * (1 - t) + t ^ 2 * (-1)) =
        2 * t * (1 + t ^ 2 * (1 - t) * (2 - 3 * t)) := by ring
    rwa [hd_eq] at hsum
  have hcont : ContinuousOn (fun x => Kcub x x) (Set.Icc u v) := fun t _ =>
    (hderiv t).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => Kcub x x) _ hlt hcont
    (fun t _ => hderiv t)
  have hc0 : 0 < c := lt_of_le_of_lt hu0 hc.1
  have hc1 : c < 1 := lt_of_lt_of_le hc.2 hv1
  have hpos_d : 0 ≤ 2 * c * (1 + c ^ 2 * (1 - c) * (2 - 3 * c)) := by
    have h1 : -1 ≤ 2 - 3 * c := by linarith
    have h2 : c ^ 2 * (1 - c) ≤ 1 := by nlinarith [sq_nonneg c]
    have h3 : 0 ≤ c ^ 2 * (1 - c) := by positivity
    nlinarith
  rw [hslope] at hpos_d
  have hdiff : 0 < v - u := sub_pos.mpr hlt
  have := mul_nonneg hpos_d (le_of_lt hdiff)
  rw [div_mul_cancel₀ _ (ne_of_gt hdiff)] at this
  linarith

/- #### Pure-`Nat` Fixed-Point Scale `S = 10^8` and Verified `log`/`h`/`g` Bounds -/

def S : ℕ := 100000000

def cnat (a b : ℕ) : ℕ := (a + b - 1) / b

def atanhPosLo (ti : ℕ) : ℕ :=
  let t2 := (ti * ti) / S
  let t3 := (t2 * ti) / S
  let t5 := (t3 * t2) / S
  let t7 := (t5 * t2) / S
  2 * ti + (2 * t3) / 3 + (2 * t5) / 5 + (2 * t7) / 7

def atanhPosHi (ti : ℕ) : ℕ :=
  let t2 := cnat (ti * ti) S
  let t3 := cnat (t2 * ti) S
  let t5 := cnat (t3 * t2) S
  let t7 := cnat (t5 * t2) S
  2 * ti + cnat (2 * t3) 3 + cnat (2 * t5) 5 + cnat (2 * t7) 7 + 13

def atanhGe1 (p q : ℕ) : ℕ × ℕ :=
  let num := p - q
  let den := p + q
  (atanhPosLo ((S * num) / den), atanhPosHi (cnat (S * num) den))

def LN2_LO : ℕ := 69314709
def LN2_HI : ℕ := 69314763

def shiftGe1 : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, p, q, k =>
    if p > 2 * q then shiftGe1 fuel p (2 * q) (k + 1)
    else some (p, q, k)

def logPosNat (p q : ℕ) : Option (ℕ × ℕ) :=
  match shiftGe1 64 p q 0 with
  | none => none
  | some (p', q', k) =>
    if 3 * p' ≤ 4 * q' then
      let (lo, hi) := atanhGe1 p' q'
      some (k * LN2_LO + lo, k * LN2_HI + hi)
    else
      let num := 2 * q' - p'
      let den := 2 * q' + p'
      let loSub := atanhPosLo ((S * num) / den)
      let hiSub := atanhPosHi (cnat (S * num) den)
      some (k * LN2_LO + (LN2_LO - hiSub), k * LN2_HI + (LN2_HI - loSub))

def hNat (p q : ℕ) : Option (ℕ × ℕ) :=
  match logPosNat q p, logPosNat q (q - p) with
  | some (l1Lo, l1Hi), some (l2Lo, l2Hi) =>
    some ((p * l1Lo + (q - p) * l2Lo) / q, cnat (p * l1Hi + (q - p) * l2Hi) q)
  | _, _ => none

def gNat (p q : ℕ) : Option (ℕ × ℕ) :=
  match hNat p q with
  | some (hlo, hhi) => some ((q * hlo) / p, cnat (q * hhi) p)
  | none => none

def gpNat (p q : ℕ) : Option (ℕ × ℕ) :=
  match logPosNat q (q - p) with
  | some (l2Lo, l2Hi) => some ((q * l2Lo) / p, cnat (q * l2Hi) p)
  | none => none

def hKdiagLoNat (p q : ℕ) : Option ℕ :=
  let uLo := (S * p) / q
  let uHi := min (cnat (S * p) q) S
  let u2Lo := (uLo * uLo) / S
  let fLo := (u2Lo * (S - uLo)) / S
  let kLo := u2Lo + (fLo * fLo) / S
  let u2Hi := cnat (uHi * uHi) S
  let fHi := cnat (u2Hi * (S - uHi)) S
  let kHi := min (u2Hi + cnat (fHi * fHi) S) S
  if kLo == 0 || kHi ≥ S then some 0
  else match hNat kLo S, hNat kHi S with
    | some (a, _), some (b, _) => some (min a b)
    | _, _ => none

lemma S_pos : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num

lemma natDiv_le_real (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hb']
  exact_mod_cast Nat.div_mul_le_self a b

lemma real_le_cnat (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (cnat a b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hb']
  have hnat : a ≤ cnat a b * b := by
    unfold cnat
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm]
    omega
  exact_mod_cast hnat

lemma atanh_poly_lo {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t + (2 / 3) * t ^ 3 + (2 / 5) * t ^ 5 + (2 / 7) * t ^ 7 ≤
      Real.log ((1 + t) / (1 - t)) := by
  by_cases h0 : t = 0
  · subst h0; norm_num
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  let F : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) -
    (2 * x + (2 / 3) * x ^ 3 + (2 / 5) * x ^ 5 + (2 / 7) * x ^ 7)
  have hderiv : ∀ x ∈ Set.Icc 0 t,
      HasDerivAt F (2 * x ^ 8 / (1 - x ^ 2)) x := fun x hx => by
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1m : 0 < 1 - x := by linarith
    have hlog : HasDerivAt (fun y => Real.log (1 + y) - Real.log (1 - y))
        ((1 + x)⁻¹ * 1 - (1 - x)⁻¹ * (-1)) x := by
      have hp1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add (1 : ℝ)
      have hm1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have ha : HasDerivAt (fun y => Real.log (1 + y)) ((1 + x)⁻¹ * 1) x :=
        (Real.hasDerivAt_log (ne_of_gt h1p)).comp x hp1
      have hb : HasDerivAt (fun y => Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x :=
        (Real.hasDerivAt_log (ne_of_gt h1m)).comp x hm1
      exact ha.sub hb
    have hlog' : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)))
        ((1 + x)⁻¹ * 1 - (1 - x)⁻¹ * (-1)) x := by
      refine hlog.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by linarith [hx.1] : (-1 : ℝ) < x) hx1] with y hy
      exact Real.log_div (by linarith [hy.1]) (by linarith [hy.2])
    have hpoly : HasDerivAt
        (fun y => 2 * y + (2 / 3) * y ^ 3 + (2 / 5) * y ^ 5 + (2 / 7) * y ^ 7)
        (2 + 2 * x ^ 2 + 2 * x ^ 4 + 2 * x ^ 6) x := by
      have h1 : HasDerivAt (fun y : ℝ => 2 * y) (2 * 1) x := (hasDerivAt_id x).const_mul 2
      have h3 : HasDerivAt (fun y : ℝ => (2 / 3) * y ^ 3) ((2 / 3) * (3 * x ^ 2)) x := by
        simpa using (hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ)
      have h5 : HasDerivAt (fun y : ℝ => (2 / 5) * y ^ 5) ((2 / 5) * (5 * x ^ 4)) x := by
        simpa using (hasDerivAt_pow 5 x).const_mul (2 / 5 : ℝ)
      have h7 : HasDerivAt (fun y : ℝ => (2 / 7) * y ^ 7) ((2 / 7) * (7 * x ^ 6)) x := by
        simpa using (hasDerivAt_pow 7 x).const_mul (2 / 7 : ℝ)
      have hall := ((h1.add h3).add h5).add h7
      have heq_d : 2 * 1 + (2 / 3) * (3 * x ^ 2) + (2 / 5) * (5 * x ^ 4) + (2 / 7) * (7 * x ^ 6) =
          2 + 2 * x ^ 2 + 2 * x ^ 4 + 2 * x ^ 6 := by ring
      rwa [heq_d] at hall
    have hsub := hlog'.sub hpoly
    have hval : (1 + x)⁻¹ * 1 - (1 - x)⁻¹ * (-1) - (2 + 2 * x ^ 2 + 2 * x ^ 4 + 2 * x ^ 6) =
        2 * x ^ 8 / (1 - x ^ 2) := by
      have h1pne : 1 + x ≠ 0 := ne_of_gt h1p
      have h1mne : 1 - x ≠ 0 := ne_of_gt h1m
      have hsq : 1 - x ^ 2 ≠ 0 := by
        have : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
        rw [this]; exact mul_ne_zero h1mne h1pne
      field_simp [h1pne, h1mne, hsq]
      ring
    rwa [hval] at hsub
  have hcont : ContinuousOn F (Set.Icc 0 t) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F _ htpos hcont
    (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hpos : 0 ≤ 2 * c ^ 8 / (1 - c ^ 2) := by
    apply div_nonneg (by positivity)
    have : c < 1 := lt_trans hc.2 ht1
    nlinarith [hc.1]
  rw [hslope] at hpos
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero, sub_zero] at hpos
  have hFt : 0 ≤ F t := by
    have := mul_nonneg hpos (le_of_lt htpos)
    rwa [div_mul_cancel₀ _ (ne_of_gt htpos)] at this
  dsimp [F] at hFt
  linarith

lemma atanh_poly_hi {t : ℝ} (ht0 : 0 ≤ t) (ht5 : t ≤ 1 / 5) :
    Real.log ((1 + t) / (1 - t)) ≤
      2 * t + (2 / 3) * t ^ 3 + (2 / 5) * t ^ 5 + (2 / 7) * t ^ 7 + (25 / 108) * t ^ 9 := by
  by_cases h0 : t = 0
  · subst h0; norm_num
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  let G : ℝ → ℝ := fun x =>
    (2 * x + (2 / 3) * x ^ 3 + (2 / 5) * x ^ 5 + (2 / 7) * x ^ 7 + (25 / 108) * x ^ 9) -
      Real.log ((1 + x) / (1 - x))
  have hderiv : ∀ x ∈ Set.Icc 0 t,
      HasDerivAt G (x ^ 8 * (1 - 25 * x ^ 2) / (12 * (1 - x ^ 2))) x := fun x hx => by
    have hx5 : x ≤ 1 / 5 := le_trans hx.2 ht5
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1m : 0 < 1 - x := by linarith
    have hlog : HasDerivAt (fun y => Real.log (1 + y) - Real.log (1 - y))
        ((1 + x)⁻¹ * 1 - (1 - x)⁻¹ * (-1)) x := by
      have hp1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add (1 : ℝ)
      have hm1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have ha : HasDerivAt (fun y => Real.log (1 + y)) ((1 + x)⁻¹ * 1) x :=
        (Real.hasDerivAt_log (ne_of_gt h1p)).comp x hp1
      have hb : HasDerivAt (fun y => Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x :=
        (Real.hasDerivAt_log (ne_of_gt h1m)).comp x hm1
      exact ha.sub hb
    have hlog' : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)))
        ((1 + x)⁻¹ * 1 - (1 - x)⁻¹ * (-1)) x := by
      refine hlog.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by linarith [hx.1] : (-1 : ℝ) < x) (by linarith : x < 1)] with y hy
      exact Real.log_div (by linarith [hy.1]) (by linarith [hy.2])
    have hpoly : HasDerivAt
        (fun y => 2 * y + (2 / 3) * y ^ 3 + (2 / 5) * y ^ 5 + (2 / 7) * y ^ 7 + (25 / 108) * y ^ 9)
        (2 + 2 * x ^ 2 + 2 * x ^ 4 + 2 * x ^ 6 + (25 / 12) * x ^ 8) x := by
      have h1 : HasDerivAt (fun y : ℝ => 2 * y) (2 * 1) x := (hasDerivAt_id x).const_mul 2
      have h3 : HasDerivAt (fun y : ℝ => (2 / 3) * y ^ 3) ((2 / 3) * (3 * x ^ 2)) x := by
        simpa using (hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ)
      have h5 : HasDerivAt (fun y : ℝ => (2 / 5) * y ^ 5) ((2 / 5) * (5 * x ^ 4)) x := by
        simpa using (hasDerivAt_pow 5 x).const_mul (2 / 5 : ℝ)
      have h7 : HasDerivAt (fun y : ℝ => (2 / 7) * y ^ 7) ((2 / 7) * (7 * x ^ 6)) x := by
        simpa using (hasDerivAt_pow 7 x).const_mul (2 / 7 : ℝ)
      have h9 : HasDerivAt (fun y : ℝ => (25 / 108) * y ^ 9) ((25 / 108) * (9 * x ^ 8)) x := by
        simpa using (hasDerivAt_pow 9 x).const_mul (25 / 108 : ℝ)
      have hall := (((h1.add h3).add h5).add h7).add h9
      have heq_d : 2 * 1 + (2 / 3) * (3 * x ^ 2) + (2 / 5) * (5 * x ^ 4) + (2 / 7) * (7 * x ^ 6) +
          (25 / 108) * (9 * x ^ 8) =
          2 + 2 * x ^ 2 + 2 * x ^ 4 + 2 * x ^ 6 + (25 / 12) * x ^ 8 := by ring
      rwa [heq_d] at hall
    have hsub := hpoly.sub hlog'
    have hval : (2 + 2 * x ^ 2 + 2 * x ^ 4 + 2 * x ^ 6 + (25 / 12) * x ^ 8) -
        ((1 + x)⁻¹ * 1 - (1 - x)⁻¹ * (-1)) =
        x ^ 8 * (1 - 25 * x ^ 2) / (12 * (1 - x ^ 2)) := by
      have h1pne : 1 + x ≠ 0 := ne_of_gt h1p
      have h1mne : 1 - x ≠ 0 := ne_of_gt h1m
      have hsq : 1 - x ^ 2 ≠ 0 := by
        have : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
        rw [this]; exact mul_ne_zero h1mne h1pne
      field_simp [h1pne, h1mne, hsq]
      ring
    rwa [hval] at hsub
  have hcont : ContinuousOn G (Set.Icc 0 t) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G _ htpos hcont
    (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hc5 : c ≤ 1 / 5 := le_trans (le_of_lt hc.2) ht5
  have hpos : 0 ≤ c ^ 8 * (1 - 25 * c ^ 2) / (12 * (1 - c ^ 2)) := by
    apply div_nonneg
    · exact mul_nonneg (by positivity) (by nlinarith [hc.1])
    · nlinarith [hc.1]
  rw [hslope] at hpos
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0, sub_zero, sub_zero] at hpos
  have hGt : 0 ≤ G t := by
    have := mul_nonneg hpos (le_of_lt htpos)
    rwa [div_mul_cancel₀ _ (ne_of_gt htpos)] at this
  dsimp [G] at hGt
  linarith

lemma atanhPosLo_sound {t : ℝ} {ti : ℕ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hti : (ti : ℝ) / (S : ℝ) ≤ t) :
    (atanhPosLo ti : ℝ) / (S : ℝ) ≤ Real.log ((1 + t) / (1 - t)) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos
  have hti' : (ti : ℝ) ≤ (S : ℝ) * t := by rw [mul_comm]; exact (div_le_iff₀ hS).mp hti
  have ht2 : ((ti * ti / S : ℕ) : ℝ) ≤ (S : ℝ) * t ^ 2 := by
    have h1 := natDiv_le_real (ti * ti) S (by unfold S; omega)
    push_cast at h1
    have h2 : (ti : ℝ) * (ti : ℝ) ≤ ((S : ℝ) * t) * ((S : ℝ) * t) :=
      mul_le_mul hti' hti' (Nat.cast_nonneg _) (by positivity)
    calc ((ti * ti / S : ℕ) : ℝ) ≤ (ti : ℝ) * (ti : ℝ) / (S : ℝ) := h1
      _ ≤ ((S : ℝ) * t) * ((S : ℝ) * t) / (S : ℝ) := div_le_div_of_nonneg_right h2 (le_of_lt hS)
      _ = (S : ℝ) * t ^ 2 := by field_simp [ne_of_gt hS]
  set t2 := (ti * ti) / S
  have ht3 : ((t2 * ti / S : ℕ) : ℝ) ≤ (S : ℝ) * t ^ 3 := by
    have h1 := natDiv_le_real (t2 * ti) S (by unfold S; omega)
    push_cast at h1
    have h2 : (t2 : ℝ) * (ti : ℝ) ≤ ((S : ℝ) * t ^ 2) * ((S : ℝ) * t) :=
      mul_le_mul ht2 hti' (Nat.cast_nonneg _) (by positivity)
    calc ((t2 * ti / S : ℕ) : ℝ) ≤ (t2 : ℝ) * (ti : ℝ) / (S : ℝ) := h1
      _ ≤ ((S : ℝ) * t ^ 2) * ((S : ℝ) * t) / (S : ℝ) := div_le_div_of_nonneg_right h2 (le_of_lt hS)
      _ = (S : ℝ) * t ^ 3 := by field_simp [ne_of_gt hS]
  set t3 := (t2 * ti) / S
  have ht5 : ((t3 * t2 / S : ℕ) : ℝ) ≤ (S : ℝ) * t ^ 5 := by
    have h1 := natDiv_le_real (t3 * t2) S (by unfold S; omega)
    push_cast at h1
    have h2 : (t3 : ℝ) * (t2 : ℝ) ≤ ((S : ℝ) * t ^ 3) * ((S : ℝ) * t ^ 2) :=
      mul_le_mul ht3 ht2 (Nat.cast_nonneg _) (by positivity)
    calc ((t3 * t2 / S : ℕ) : ℝ) ≤ (t3 : ℝ) * (t2 : ℝ) / (S : ℝ) := h1
      _ ≤ ((S : ℝ) * t ^ 3) * ((S : ℝ) * t ^ 2) / (S : ℝ) := div_le_div_of_nonneg_right h2 (le_of_lt hS)
      _ = (S : ℝ) * t ^ 5 := by field_simp [ne_of_gt hS]
  set t5 := (t3 * t2) / S
  have ht7 : ((t5 * t2 / S : ℕ) : ℝ) ≤ (S : ℝ) * t ^ 7 := by
    have h1 := natDiv_le_real (t5 * t2) S (by unfold S; omega)
    push_cast at h1
    have h2 : (t5 : ℝ) * (t2 : ℝ) ≤ ((S : ℝ) * t ^ 5) * ((S : ℝ) * t ^ 2) :=
      mul_le_mul ht5 ht2 (Nat.cast_nonneg _) (by positivity)
    calc ((t5 * t2 / S : ℕ) : ℝ) ≤ (t5 : ℝ) * (t2 : ℝ) / (S : ℝ) := h1
      _ ≤ ((S : ℝ) * t ^ 5) * ((S : ℝ) * t ^ 2) / (S : ℝ) := div_le_div_of_nonneg_right h2 (le_of_lt hS)
      _ = (S : ℝ) * t ^ 7 := by field_simp [ne_of_gt hS]
  set t7 := (t5 * t2) / S
  have h3 : (((2 * t3) / 3 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * ((S : ℝ) * t ^ 3) := by
    have := natDiv_le_real (2 * t3) 3 (by omega)
    push_cast at this; linarith
  have h5 : (((2 * t5) / 5 : ℕ) : ℝ) ≤ (2 / 5 : ℝ) * ((S : ℝ) * t ^ 5) := by
    have := natDiv_le_real (2 * t5) 5 (by omega)
    push_cast at this; linarith
  have h7 : (((2 * t7) / 7 : ℕ) : ℝ) ≤ (2 / 7 : ℝ) * ((S : ℝ) * t ^ 7) := by
    have := natDiv_le_real (2 * t7) 7 (by omega)
    push_cast at this; linarith
  have hsum : (atanhPosLo ti : ℝ) ≤
      (S : ℝ) * (2 * t + (2 / 3) * t ^ 3 + (2 / 5) * t ^ 5 + (2 / 7) * t ^ 7) := by
    unfold atanhPosLo
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    change 2 * (ti : ℝ) + (((2 * t3) / 3 : ℕ) : ℝ) + (((2 * t5) / 5 : ℕ) : ℝ) +
      (((2 * t7) / 7 : ℕ) : ℝ) ≤ _
    linarith
  have hdiv : (atanhPosLo ti : ℝ) / (S : ℝ) ≤
      2 * t + (2 / 3) * t ^ 3 + (2 / 5) * t ^ 5 + (2 / 7) * t ^ 7 :=
    (div_le_iff₀ hS).mpr (by linarith)
  exact le_trans hdiv (atanh_poly_lo ht0 ht1)

lemma atanhPosHi_sound {t : ℝ} {ti : ℕ} (ht0 : 0 ≤ t) (ht5 : t ≤ 1 / 5)
    (hti : t ≤ (ti : ℝ) / (S : ℝ)) :
    Real.log ((1 + t) / (1 - t)) ≤ (atanhPosHi ti : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos
  have hti' : (S : ℝ) * t ≤ (ti : ℝ) := by rw [mul_comm]; exact (le_div_iff₀ hS).mp hti
  have ht2 : (S : ℝ) * t ^ 2 ≤ (cnat (ti * ti) S : ℝ) := by
    have h1 := real_le_cnat (ti * ti) S (by unfold S; omega)
    push_cast at h1
    have h2 : ((S : ℝ) * t) * ((S : ℝ) * t) ≤ (ti : ℝ) * (ti : ℝ) :=
      mul_le_mul hti' hti' (by positivity) (Nat.cast_nonneg _)
    calc (S : ℝ) * t ^ 2 = ((S : ℝ) * t) * ((S : ℝ) * t) / (S : ℝ) := by
          field_simp [ne_of_gt hS]
      _ ≤ (ti : ℝ) * (ti : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right h2 (le_of_lt hS)
      _ ≤ (cnat (ti * ti) S : ℝ) := h1
  set t2 := cnat (ti * ti) S
  have ht3 : (S : ℝ) * t ^ 3 ≤ (cnat (t2 * ti) S : ℝ) := by
    have h1 := real_le_cnat (t2 * ti) S (by unfold S; omega)
    push_cast at h1
    have h2 : ((S : ℝ) * t ^ 2) * ((S : ℝ) * t) ≤ (t2 : ℝ) * (ti : ℝ) :=
      mul_le_mul ht2 hti' (by positivity) (Nat.cast_nonneg _)
    calc (S : ℝ) * t ^ 3 = ((S : ℝ) * t ^ 2) * ((S : ℝ) * t) / (S : ℝ) := by
          field_simp [ne_of_gt hS]
      _ ≤ (t2 : ℝ) * (ti : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right h2 (le_of_lt hS)
      _ ≤ (cnat (t2 * ti) S : ℝ) := h1
  set t3 := cnat (t2 * ti) S
  have ht5' : (S : ℝ) * t ^ 5 ≤ (cnat (t3 * t2) S : ℝ) := by
    have h1 := real_le_cnat (t3 * t2) S (by unfold S; omega)
    push_cast at h1
    have h2 : ((S : ℝ) * t ^ 3) * ((S : ℝ) * t ^ 2) ≤ (t3 : ℝ) * (t2 : ℝ) :=
      mul_le_mul ht3 ht2 (by positivity) (Nat.cast_nonneg _)
    calc (S : ℝ) * t ^ 5 = ((S : ℝ) * t ^ 3) * ((S : ℝ) * t ^ 2) / (S : ℝ) := by
          field_simp [ne_of_gt hS]
      _ ≤ (t3 : ℝ) * (t2 : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right h2 (le_of_lt hS)
      _ ≤ (cnat (t3 * t2) S : ℝ) := h1
  set t5 := cnat (t3 * t2) S
  have ht7 : (S : ℝ) * t ^ 7 ≤ (cnat (t5 * t2) S : ℝ) := by
    have h1 := real_le_cnat (t5 * t2) S (by unfold S; omega)
    push_cast at h1
    have h2 : ((S : ℝ) * t ^ 5) * ((S : ℝ) * t ^ 2) ≤ (t5 : ℝ) * (t2 : ℝ) :=
      mul_le_mul ht5' ht2 (by positivity) (Nat.cast_nonneg _)
    calc (S : ℝ) * t ^ 7 = ((S : ℝ) * t ^ 5) * ((S : ℝ) * t ^ 2) / (S : ℝ) := by
          field_simp [ne_of_gt hS]
      _ ≤ (t5 : ℝ) * (t2 : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right h2 (le_of_lt hS)
      _ ≤ (cnat (t5 * t2) S : ℝ) := h1
  set t7 := cnat (t5 * t2) S
  have h3 : (2 / 3 : ℝ) * ((S : ℝ) * t ^ 3) ≤ (cnat (2 * t3) 3 : ℝ) := by
    have := real_le_cnat (2 * t3) 3 (by omega)
    push_cast at this; linarith
  have h5 : (2 / 5 : ℝ) * ((S : ℝ) * t ^ 5) ≤ (cnat (2 * t5) 5 : ℝ) := by
    have := real_le_cnat (2 * t5) 5 (by omega)
    push_cast at this; linarith
  have h7 : (2 / 7 : ℝ) * ((S : ℝ) * t ^ 7) ≤ (cnat (2 * t7) 7 : ℝ) := by
    have := real_le_cnat (2 * t7) 7 (by omega)
    push_cast at this; linarith
  have h9 : (S : ℝ) * ((25 / 108) * t ^ 9) ≤ (13 : ℝ) := by
    have ht9 : t ^ 9 ≤ (1 / 5 : ℝ) ^ 9 := pow_le_pow_left₀ ht0 ht5 9
    have hSval : (S : ℝ) = 100000000 := by unfold S; norm_num
    rw [hSval]
    nlinarith
  have hsum : (S : ℝ) *
      (2 * t + (2 / 3) * t ^ 3 + (2 / 5) * t ^ 5 + (2 / 7) * t ^ 7 + (25 / 108) * t ^ 9) ≤
      (atanhPosHi ti : ℝ) := by
    unfold atanhPosHi
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    change _ ≤ 2 * (ti : ℝ) + (cnat (2 * t3) 3 : ℝ) + (cnat (2 * t5) 5 : ℝ) +
      (cnat (2 * t7) 7 : ℝ) + 13
    linarith
  have hdiv : 2 * t + (2 / 3) * t ^ 3 + (2 / 5) * t ^ 5 + (2 / 7) * t ^ 7 + (25 / 108) * t ^ 9 ≤
      (atanhPosHi ti : ℝ) / (S : ℝ) :=
    (le_div_iff₀ hS).mpr (by linarith)
  exact le_trans (atanh_poly_hi ht0 ht5) hdiv

lemma atanhGe1_sound {p q : ℕ} (hq : 0 < q) (hqp : q ≤ p) (h34 : 3 * p ≤ 4 * q) :
    ((atanhGe1 p q).1 : ℝ) / (S : ℝ) ≤ Real.log ((p : ℝ) / (q : ℝ)) ∧
      Real.log ((p : ℝ) / (q : ℝ)) ≤ ((atanhGe1 p q).2 : ℝ) / (S : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpR : (q : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hqp
  have hden_pos : 0 < p + q := by omega
  have hdenR : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by linarith
  let t : ℝ := ((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hdenR)
  have ht5 : t ≤ 1 / 5 := by
    rw [div_le_div_iff₀ hdenR (by norm_num : (0 : ℝ) < 5)]
    have : (3 : ℝ) * (p : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast h34
    linarith
  have hratio : (1 + t) / (1 - t) = (p : ℝ) / (q : ℝ) := by
    dsimp [t]
    field_simp [ne_of_gt hdenR, ne_of_gt hqR]
    ring
  rw [← hratio]
  have hnum_cast : ((p - q : ℕ) : ℝ) = (p : ℝ) - (q : ℝ) := Nat.cast_sub hqp
  have hlo_t : (((S * (p - q)) / (p + q) : ℕ) : ℝ) / (S : ℝ) ≤ t := by
    have h1 := natDiv_le_real (S * (p - q)) (p + q) hden_pos
    rw [div_le_iff₀ S_pos]
    calc (((S * (p - q)) / (p + q) : ℕ) : ℝ)
        ≤ ((S * (p - q) : ℕ) : ℝ) / ((p + q : ℕ) : ℝ) := h1
      _ = t * (S : ℝ) := by
          push_cast [hnum_cast]; dsimp [t]; ring
  have hhi_t : t ≤ (cnat (S * (p - q)) (p + q) : ℝ) / (S : ℝ) := by
    have h1 := real_le_cnat (S * (p - q)) (p + q) hden_pos
    rw [le_div_iff₀ S_pos]
    calc t * (S : ℝ)
        = ((S * (p - q) : ℕ) : ℝ) / ((p + q : ℕ) : ℝ) := by
          push_cast [hnum_cast]; dsimp [t]; ring
      _ ≤ (cnat (S * (p - q)) (p + q) : ℝ) := h1
  exact ⟨atanhPosLo_sound ht0 (by linarith) hlo_t, atanhPosHi_sound ht0 ht5 hhi_t⟩

lemma ln2_bounds :
    (LN2_LO : ℝ) / (S : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (LN2_HI : ℝ) / (S : ℝ) := by
  have h43 := atanhGe1_sound (p := 4) (q := 3) (by omega) (by omega) (by omega)
  have h98 := atanhGe1_sound (p := 9) (q := 8) (by omega) (by omega) (by omega)
  have hlog2 : Real.log (2 : ℝ) = 2 * Real.log ((4 : ℝ) / 3) + Real.log ((9 : ℝ) / 8) := by
    have hmul : (2 : ℝ) = ((4 : ℝ) / 3 * ((4 : ℝ) / 3)) * ((9 : ℝ) / 8) := by norm_num
    conv_lhs => rw [hmul]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hlo_eq : 2 * (atanhGe1 4 3).1 + (atanhGe1 9 8).1 = LN2_LO := by decide
  have hhi_eq : 2 * (atanhGe1 4 3).2 + (atanhGe1 9 8).2 = LN2_HI := by decide
  rw [hlog2, ← hlo_eq, ← hhi_eq]
  push_cast at h43 h98 ⊢
  constructor
  · rw [add_div, mul_div_assoc]; linarith
  · rw [add_div, mul_div_assoc]; linarith

lemma shiftGe1_sound : ∀ fuel p q k p' q' k',
    shiftGe1 fuel p q k = some (p', q', k') →
    0 < q → q ≤ p →
    p' = p ∧ k ≤ k' ∧ q' = q * 2 ^ (k' - k) ∧ q' ≤ p' ∧ p' ≤ 2 * q' := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [shiftGe1] at h
  | succ f ih =>
    intro p q k p' q' k' h hq hqp
    simp only [shiftGe1] at h
    split_ifs at h with hgt
    · obtain ⟨hp', hk', hq', hle1, hle2⟩ := ih p (2 * q) (k + 1) p' q' k' h (by omega) (by omega)
      refine ⟨hp', by omega, ?_, hle1, hle2⟩
      rw [hq']
      have he : k' - k = (k' - (k + 1)) + 1 := by omega
      rw [he, pow_succ]
      ring
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, le_rfl, by simp, hqp, by omega⟩

lemma logPosNat_sound {p q lo hi : ℕ} (hq : 0 < q) (hqp : q ≤ p)
    (h : logPosNat p q = some (lo, hi)) :
    (lo : ℝ) / (S : ℝ) ≤ Real.log ((p : ℝ) / (q : ℝ)) ∧
      Real.log ((p : ℝ) / (q : ℝ)) ≤ (hi : ℝ) / (S : ℝ) := by
  unfold logPosNat at h
  cases hs : shiftGe1 64 p q 0 with
  | none => rw [hs] at h; cases h
  | some v =>
    rcases v with ⟨p', q', k⟩
    rw [hs] at h
    obtain ⟨hp'_eq, _, hq'_eq, hq'p, hp2q'⟩ := shiftGe1_sound 64 p q 0 p' q' k hs hq hqp
    rw [hp'_eq] at h hq'p hp2q'
    dsimp only at h
    simp only [Nat.sub_zero] at hq'_eq
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hq'pos : 0 < q' := by rw [hq'_eq]; positivity
    have hq'R : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'pos
    have hpR : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hqR (Nat.cast_le.mpr hqp)
    have hlog_split : Real.log ((p : ℝ) / (q : ℝ)) =
        (k : ℝ) * Real.log 2 + Real.log ((p : ℝ) / (q' : ℝ)) := by
      have hrat : (p : ℝ) / (q : ℝ) = (2 : ℝ) ^ k * ((p : ℝ) / (q' : ℝ)) := by
        have hq'R_eq : (q' : ℝ) = (q : ℝ) * (2 : ℝ) ^ k := by exact_mod_cast hq'_eq
        rw [hq'R_eq]
        field_simp [ne_of_gt hqR]
      rw [hrat, Real.log_mul (by positivity) (ne_of_gt (div_pos hpR hq'R)), Real.log_pow]
    have ⟨hln2Lo, hln2Hi⟩ := ln2_bounds
    split_ifs at h with h34
    · injection h with hpair
      have hlo_eq : lo = k * LN2_LO + (atanhGe1 p q').1 := (Prod.mk.inj hpair).1.symm
      have hhi_eq : hi = k * LN2_HI + (atanhGe1 p q').2 := (Prod.mk.inj hpair).2.symm
      obtain ⟨haLo, haHi⟩ := atanhGe1_sound hq'pos hq'p h34
      rw [hlo_eq, hhi_eq, hlog_split]
      push_cast
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      constructor
      · have : ((k : ℝ) * (LN2_LO : ℝ) + ((atanhGe1 p q').1 : ℝ)) / (S : ℝ) =
            (k : ℝ) * ((LN2_LO : ℝ) / (S : ℝ)) + ((atanhGe1 p q').1 : ℝ) / (S : ℝ) := by ring
        rw [this]; nlinarith
      · have : ((k : ℝ) * (LN2_HI : ℝ) + ((atanhGe1 p q').2 : ℝ)) / (S : ℝ) =
            (k : ℝ) * ((LN2_HI : ℝ) / (S : ℝ)) + ((atanhGe1 p q').2 : ℝ) / (S : ℝ) := by ring
        rw [this]; nlinarith
    · injection h with hpair
      have hlo_eq : lo = k * LN2_LO + (LN2_LO - atanhPosHi (cnat (S * (2 * q' - p)) (2 * q' + p))) :=
        (Prod.mk.inj hpair).1.symm
      have hhi_eq : hi = k * LN2_HI + (LN2_HI - atanhPosLo ((S * (2 * q' - p)) / (2 * q' + p))) :=
        (Prod.mk.inj hpair).2.symm
      set num := 2 * q' - p
      set den := 2 * q' + p
      set loSub := atanhPosLo ((S * num) / den)
      set hiSub := atanhPosHi (cnat (S * num) den)
      have hden_pos : 0 < den := by omega
      have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos
      let t : ℝ := (2 * (q' : ℝ) - (p : ℝ)) / (2 * (q' : ℝ) + (p : ℝ))
      have hp2R : (p : ℝ) ≤ 2 * (q' : ℝ) := by exact_mod_cast hp2q'
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht5 : t ≤ 1 / 5 := by
        have h43 : 4 * (q' : ℝ) < 3 * (p : ℝ) := by exact_mod_cast (show 4 * q' < 3 * p by omega)
        dsimp [t]
        rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 5)]
        linarith
      have hratio : (1 + t) / (1 - t) = (2 * (q' : ℝ)) / (p : ℝ) := by
        dsimp [t]
        field_simp [show (2 * (q' : ℝ) + (p : ℝ)) ≠ 0 by linarith, ne_of_gt hpR]
        ring
      have hnum_cast : (num : ℝ) = 2 * (q' : ℝ) - (p : ℝ) := by
        dsimp [num]; rw [Nat.cast_sub hp2q']; push_cast; ring
      have hden_cast : (den : ℝ) = 2 * (q' : ℝ) + (p : ℝ) := by
        dsimp [den]; push_cast; ring
      have hlo_sub : (loSub : ℝ) / (S : ℝ) ≤ Real.log ((2 * (q' : ℝ)) / (p : ℝ)) := by
        rw [← hratio]
        apply atanhPosLo_sound ht0 (by linarith)
        have h1 := natDiv_le_real (S * num) den hden_pos
        rw [div_le_iff₀ S_pos]
        calc (((S * num) / den : ℕ) : ℝ)
            ≤ ((S * num : ℕ) : ℝ) / (den : ℝ) := h1
          _ = t * (S : ℝ) := by push_cast [hnum_cast, hden_cast]; dsimp [t]; ring
      have hhi_sub : Real.log ((2 * (q' : ℝ)) / (p : ℝ)) ≤ (hiSub : ℝ) / (S : ℝ) := by
        rw [← hratio]
        apply atanhPosHi_sound ht0 ht5
        have h1 := real_le_cnat (S * num) den hden_pos
        rw [le_div_iff₀ S_pos]
        calc t * (S : ℝ)
            = ((S * num : ℕ) : ℝ) / (den : ℝ) := by push_cast [hnum_cast, hden_cast]; dsimp [t]; ring
          _ ≤ (cnat (S * num) den : ℝ) := h1
      have hlog_rem : Real.log ((p : ℝ) / (q' : ℝ)) = Real.log 2 - Real.log ((2 * (q' : ℝ)) / (p : ℝ)) := by
        rw [Real.log_div (ne_of_gt hpR) (ne_of_gt hq'R),
          Real.log_div (by positivity) (ne_of_gt hpR),
          Real.log_mul (by norm_num) (ne_of_gt hq'R)]
        ring
      have hrem_nonneg : 0 ≤ Real.log ((p : ℝ) / (q' : ℝ)) :=
        Real.log_nonneg ((one_le_div hq'R).mpr (Nat.cast_le.mpr hq'p))
      have hlo_rem : ((LN2_LO - hiSub : ℕ) : ℝ) / (S : ℝ) ≤ Real.log ((p : ℝ) / (q' : ℝ)) := by
        by_cases hsub : hiSub ≤ LN2_LO
        · rw [Nat.cast_sub hsub, sub_div, hlog_rem]; linarith
        · have : LN2_LO - hiSub = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hsub)
          rw [this]; simpa using hrem_nonneg
      have hloSub_le_LN2Hi : loSub ≤ LN2_HI := by
        have h2le : (2 * (q' : ℝ)) / (p : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hpR]
          have : (q' : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hq'p
          linarith
        have hlog_le : Real.log ((2 * (q' : ℝ)) / (p : ℝ)) ≤ Real.log 2 :=
          Real.log_le_log (by positivity) h2le
        have hR : (loSub : ℝ) ≤ (LN2_HI : ℝ) := by
          have : (loSub : ℝ) / (S : ℝ) ≤ (LN2_HI : ℝ) / (S : ℝ) := le_trans hlo_sub (le_trans hlog_le hln2Hi)
          exact (div_le_div_iff_of_pos_right S_pos).mp this
        exact_mod_cast hR
      have hhi_rem : Real.log ((p : ℝ) / (q' : ℝ)) ≤ ((LN2_HI - loSub : ℕ) : ℝ) / (S : ℝ) := by
        rw [Nat.cast_sub hloSub_le_LN2Hi, sub_div, hlog_rem]; linarith
      rw [hlo_eq, hhi_eq, hlog_split]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      constructor
      · push_cast
        have : ((k : ℝ) * (LN2_LO : ℝ) + ((LN2_LO - hiSub : ℕ) : ℝ)) / (S : ℝ) =
            (k : ℝ) * ((LN2_LO : ℝ) / (S : ℝ)) + ((LN2_LO - hiSub : ℕ) : ℝ) / (S : ℝ) := by ring
        rw [this]; nlinarith
      · push_cast
        have : ((k : ℝ) * (LN2_HI : ℝ) + ((LN2_HI - loSub : ℕ) : ℝ)) / (S : ℝ) =
            (k : ℝ) * ((LN2_HI : ℝ) / (S : ℝ)) + ((LN2_HI - loSub : ℕ) : ℝ) / (S : ℝ) := by ring
        rw [this]; nlinarith

lemma hNat_sound {p q lo hi : ℕ} (hp : 0 < p) (hpq : p < q)
    (h : hNat p q = some (lo, hi)) :
    (lo : ℝ) / (S : ℝ) ≤ binEnt ((p : ℝ) / (q : ℝ)) ∧
      binEnt ((p : ℝ) / (q : ℝ)) ≤ (hi : ℝ) / (S : ℝ) := by
  unfold hNat at h
  cases h1 : logPosNat q p with
  | none => rw [h1] at h; cases h
  | some v1 =>
    rcases v1 with ⟨l1Lo, l1Hi⟩
    cases h2 : logPosNat q (q - p) with
    | none => rw [h1, h2] at h; cases h
    | some v2 =>
      rcases v2 with ⟨l2Lo, l2Hi⟩
      rw [h1, h2] at h
      injection h with hpair
      have hlo_eq : lo = (p * l1Lo + (q - p) * l2Lo) / q := (Prod.mk.inj hpair).1.symm
      have hhi_eq : hi = cnat (p * l1Hi + (q - p) * l2Hi) q := (Prod.mk.inj hpair).2.symm
      have hq : 0 < q := lt_trans hp hpq
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      have hqpR : (0 : ℝ) < ((q - p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub : ((q - p : ℕ) : ℝ) = (q : ℝ) - (p : ℝ) := Nat.cast_sub (le_of_lt hpq)
      obtain ⟨hl1Lo, hl1Hi⟩ := logPosNat_sound hp (le_of_lt hpq) h1
      obtain ⟨hl2Lo, hl2Hi⟩ := logPosNat_sound (by omega) (Nat.sub_le q p) h2
      have hx0 : (0 : ℝ) < (p : ℝ) / (q : ℝ) := div_pos hpR hqR
      have hx1 : (p : ℝ) / (q : ℝ) < 1 := (div_lt_one hqR).mpr (Nat.cast_lt.mpr hpq)
      have hbin : binEnt ((p : ℝ) / (q : ℝ)) =
          ((p : ℝ) * Real.log ((q : ℝ) / (p : ℝ)) +
            ((q - p : ℕ) : ℝ) * Real.log ((q : ℝ) / ((q - p : ℕ) : ℝ))) / (q : ℝ) := by
        rw [binEnt_eq_of_Ioo hx0 hx1]
        have h1m : 1 - (p : ℝ) / (q : ℝ) = ((q - p : ℕ) : ℝ) / (q : ℝ) := by
          rw [hsub]; field_simp [ne_of_gt hqR]
        rw [h1m, Real.log_div (ne_of_gt hpR) (ne_of_gt hqR),
          Real.log_div (ne_of_gt hqR) (ne_of_gt hpR),
          Real.log_div (ne_of_gt hqpR) (ne_of_gt hqR),
          Real.log_div (ne_of_gt hqR) (ne_of_gt hqpR)]
        ring
      rw [hlo_eq, hhi_eq, hbin]
      constructor
      · have hdiv := natDiv_le_real (p * l1Lo + (q - p) * l2Lo) q hq
        have hmul : (p : ℝ) * ((l1Lo : ℝ) / (S : ℝ)) + ((q - p : ℕ) : ℝ) * ((l2Lo : ℝ) / (S : ℝ)) ≤
            (p : ℝ) * Real.log ((q : ℝ) / (p : ℝ)) +
              ((q - p : ℕ) : ℝ) * Real.log ((q : ℝ) / ((q - p : ℕ) : ℝ)) := by nlinarith
        calc (((p * l1Lo + (q - p) * l2Lo) / q : ℕ) : ℝ) / (S : ℝ)
            ≤ (((p * l1Lo + (q - p) * l2Lo : ℕ) : ℝ) / (q : ℝ)) / (S : ℝ) :=
              div_le_div_of_nonneg_right hdiv (le_of_lt S_pos)
          _ = ((p : ℝ) * ((l1Lo : ℝ) / (S : ℝ)) + ((q - p : ℕ) : ℝ) * ((l2Lo : ℝ) / (S : ℝ))) / (q : ℝ) := by
              push_cast; ring
          _ ≤ _ := div_le_div_of_nonneg_right hmul (le_of_lt hqR)
      · have hcn := real_le_cnat (p * l1Hi + (q - p) * l2Hi) q hq
        have hmul : (p : ℝ) * Real.log ((q : ℝ) / (p : ℝ)) +
              ((q - p : ℕ) : ℝ) * Real.log ((q : ℝ) / ((q - p : ℕ) : ℝ)) ≤
            (p : ℝ) * ((l1Hi : ℝ) / (S : ℝ)) + ((q - p : ℕ) : ℝ) * ((l2Hi : ℝ) / (S : ℝ)) := by nlinarith
        calc _ ≤ ((p : ℝ) * ((l1Hi : ℝ) / (S : ℝ)) + ((q - p : ℕ) : ℝ) * ((l2Hi : ℝ) / (S : ℝ))) / (q : ℝ) :=
              div_le_div_of_nonneg_right hmul (le_of_lt hqR)
          _ = (((p * l1Hi + (q - p) * l2Hi : ℕ) : ℝ) / (q : ℝ)) / (S : ℝ) := by
              push_cast; ring
          _ ≤ (cnat (p * l1Hi + (q - p) * l2Hi) q : ℝ) / (S : ℝ) :=
              div_le_div_of_nonneg_right hcn (le_of_lt S_pos)

lemma gFun_log_div {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    gFun (Real.log ((q : ℝ) / (p : ℝ))) = ((q : ℝ) / (p : ℝ)) * binEnt ((p : ℝ) / (q : ℝ)) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_trans hp hpq)
  unfold gFun
  rw [Real.exp_log (div_pos hqR hpR), Real.exp_neg, Real.exp_log (div_pos hqR hpR), inv_div]

lemma gNat_sound {p q lo hi : ℕ} (hp : 0 < p) (hpq : p < q)
    (h : gNat p q = some (lo, hi)) :
    (lo : ℝ) / (S : ℝ) ≤ gFun (Real.log ((q : ℝ) / (p : ℝ))) ∧
      gFun (Real.log ((q : ℝ) / (p : ℝ))) ≤ (hi : ℝ) / (S : ℝ) := by
  unfold gNat at h
  cases hh : hNat p q with
  | none => rw [hh] at h; cases h
  | some v =>
    rcases v with ⟨hlo, hhi⟩
    rw [hh] at h
    injection h with hpair
    have hlo_eq : lo = (q * hlo) / p := (Prod.mk.inj hpair).1.symm
    have hhi_eq : hi = cnat (q * hhi) p := (Prod.mk.inj hpair).2.symm
    obtain ⟨h1, h2⟩ := hNat_sound hp hpq hh
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_trans hp hpq)
    rw [hlo_eq, hhi_eq, gFun_log_div hp hpq]
    constructor
    · have hd := natDiv_le_real (q * hlo) p hp
      calc (((q * hlo) / p : ℕ) : ℝ) / (S : ℝ)
          ≤ (((q * hlo : ℕ) : ℝ) / (p : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hd (le_of_lt S_pos)
        _ = ((q : ℝ) / (p : ℝ)) * ((hlo : ℝ) / (S : ℝ)) := by push_cast; ring
        _ ≤ ((q : ℝ) / (p : ℝ)) * binEnt ((p : ℝ) / (q : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos hqR hpR))
    · have hc := real_le_cnat (q * hhi) p hp
      calc ((q : ℝ) / (p : ℝ)) * binEnt ((p : ℝ) / (q : ℝ))
          ≤ ((q : ℝ) / (p : ℝ)) * ((hhi : ℝ) / (S : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt (div_pos hqR hpR))
        _ = (((q * hhi : ℕ) : ℝ) / (p : ℝ)) / (S : ℝ) := by push_cast; ring
        _ ≤ (cnat (q * hhi) p : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hc (le_of_lt S_pos)

lemma gpNat_sound {p q lo hi : ℕ} (hp : 0 < p) (hpq : p < q)
    (h : gpNat p q = some (lo, hi)) :
    (lo : ℝ) / (S : ℝ) ≤ -Real.exp (Real.log ((q : ℝ) / (p : ℝ))) *
        Real.log (1 - Real.exp (-Real.log ((q : ℝ) / (p : ℝ)))) ∧
      -Real.exp (Real.log ((q : ℝ) / (p : ℝ))) *
        Real.log (1 - Real.exp (-Real.log ((q : ℝ) / (p : ℝ)))) ≤ (hi : ℝ) / (S : ℝ) := by
  unfold gpNat at h
  cases hl : logPosNat q (q - p) with
  | none => rw [hl] at h; cases h
  | some v =>
    rcases v with ⟨l2Lo, l2Hi⟩
    rw [hl] at h
    injection h with hpair
    have hlo_eq : lo = (q * l2Lo) / p := (Prod.mk.inj hpair).1.symm
    have hhi_eq : hi = cnat (q * l2Hi) p := (Prod.mk.inj hpair).2.symm
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_trans hp hpq)
    have hqpR : (0 : ℝ) < ((q - p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : ((q - p : ℕ) : ℝ) = (q : ℝ) - (p : ℝ) := Nat.cast_sub (le_of_lt hpq)
    obtain ⟨h1, h2⟩ := logPosNat_sound (by omega) (Nat.sub_le q p) hl
    have hval : -Real.exp (Real.log ((q : ℝ) / (p : ℝ))) *
        Real.log (1 - Real.exp (-Real.log ((q : ℝ) / (p : ℝ)))) =
        ((q : ℝ) / (p : ℝ)) * Real.log ((q : ℝ) / ((q - p : ℕ) : ℝ)) := by
      rw [Real.exp_log (div_pos hqR hpR), Real.exp_neg, Real.exp_log (div_pos hqR hpR), inv_div]
      have h1m : 1 - (p : ℝ) / (q : ℝ) = ((q - p : ℕ) : ℝ) / (q : ℝ) := by
        rw [hsub]; field_simp [ne_of_gt hqR]
      rw [h1m, Real.log_div (ne_of_gt hqpR) (ne_of_gt hqR),
        Real.log_div (ne_of_gt hqR) (ne_of_gt hqpR)]
      ring
    rw [hlo_eq, hhi_eq, hval]
    constructor
    · have hd := natDiv_le_real (q * l2Lo) p hp
      calc (((q * l2Lo) / p : ℕ) : ℝ) / (S : ℝ)
          ≤ (((q * l2Lo : ℕ) : ℝ) / (p : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hd (le_of_lt S_pos)
        _ = ((q : ℝ) / (p : ℝ)) * ((l2Lo : ℝ) / (S : ℝ)) := by push_cast; ring
        _ ≤ ((q : ℝ) / (p : ℝ)) * Real.log ((q : ℝ) / ((q - p : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos hqR hpR))
    · have hc := real_le_cnat (q * l2Hi) p hp
      calc ((q : ℝ) / (p : ℝ)) * Real.log ((q : ℝ) / ((q - p : ℕ) : ℝ))
          ≤ ((q : ℝ) / (p : ℝ)) * ((l2Hi : ℝ) / (S : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt (div_pos hqR hpR))
        _ = (((q * l2Hi : ℕ) : ℝ) / (p : ℝ)) / (S : ℝ) := by push_cast; ring
        _ ≤ (cnat (q * l2Hi) p : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hc (le_of_lt S_pos)

lemma hKdiagLoNat_sound {p q r : ℕ} (hp : 0 < p) (hpq : p < q)
    (h : hKdiagLoNat p q = some r) :
    (r : ℝ) / (S : ℝ) ≤ binEnt (Kcub ((p : ℝ) / (q : ℝ)) ((p : ℝ) / (q : ℝ))) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos
  have hS_nat : 0 < S := by unfold S; omega
  have hq : 0 < q := lt_trans hp hpq
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hu0 : (0 : ℝ) < (p : ℝ) / (q : ℝ) := div_pos hpR hqR
  have hu1 : (p : ℝ) / (q : ℝ) < 1 := (div_lt_one hqR).mpr (Nat.cast_lt.mpr hpq)
  unfold hKdiagLoNat at h
  dsimp only at h
  set uLo := (S * p) / q
  set uHi := min (cnat (S * p) q) S
  set u2Lo := (uLo * uLo) / S
  set fLo := (u2Lo * (S - uLo)) / S
  set kLo := u2Lo + (fLo * fLo) / S
  set u2Hi := cnat (uHi * uHi) S
  set fHi := cnat (u2Hi * (S - uHi)) S
  set kHi := min (u2Hi + cnat (fHi * fHi) S) S
  by_cases hguard : (kLo == 0 || decide (kHi ≥ S)) = true
  · rw [if_pos hguard] at h
    injection h with hr
    rw [← hr]; simp only [Nat.cast_zero, zero_div]
    exact binEnt_nonneg (le_of_lt (Kcub_pos hu0 (le_of_lt hu1) hu0 (le_of_lt hu1)))
      (le_of_lt (Kcub_lt_one hu0 hu1 hu0 hu1))
  · rw [if_neg hguard] at h
    have hkLo_pos : 0 < kLo := by
      have hne0 : kLo ≠ 0 := by intro hz; simp [hz] at hguard
      exact Nat.pos_of_ne_zero hne0
    have hkHi_lt : kHi < S := by
      have : decide (kHi ≥ S) = false := by
        cases hc : decide (kHi ≥ S)
        · rfl
        · simp [hc] at hguard
      exact Nat.lt_of_not_ge (of_decide_eq_false this)
    cases h1 : hNat kLo S with
    | none => rw [h1] at h; cases h
    | some v1 =>
      rcases v1 with ⟨a, a'⟩
      cases h2 : hNat kHi S with
      | none => rw [h1, h2] at h; cases h
      | some v2 =>
        rcases v2 with ⟨b, b'⟩
        rw [h1, h2] at h
        injection h with hr
        rw [← hr]
        -- Show kLo / S ≤ Kcub (uLo / S) (uLo / S) ≤ Kcub (p/q) (p/q) ≤ Kcub (uHi / S) (uHi / S) ≤ kHi / S
        have huLo_le : (uLo : ℝ) / (S : ℝ) ≤ (p : ℝ) / (q : ℝ) := by
          have hd := natDiv_le_real (S * p) q hq
          rw [div_le_iff₀ hS]
          calc (uLo : ℝ) ≤ ((S * p : ℕ) : ℝ) / (q : ℝ) := hd
            _ = (p : ℝ) / (q : ℝ) * (S : ℝ) := by push_cast; ring
        have huLo_le_S : uLo ≤ S := by
          have : (uLo : ℝ) ≤ (S : ℝ) := by
            have := le_trans huLo_le (le_of_lt hu1)
            exact (div_le_one hS).mp this
          exact_mod_cast this
        have huHi_ge : (p : ℝ) / (q : ℝ) ≤ (uHi : ℝ) / (S : ℝ) := by
          have hc := real_le_cnat (S * p) q hq
          have hSp_le : (p : ℝ) / (q : ℝ) ≤ (cnat (S * p) q : ℝ) / (S : ℝ) := by
            rw [le_div_iff₀ hS]
            calc (p : ℝ) / (q : ℝ) * (S : ℝ) = ((S * p : ℕ) : ℝ) / (q : ℝ) := by push_cast; ring
              _ ≤ (cnat (S * p) q : ℝ) := hc
          dsimp [uHi]
          by_cases hmin : cnat (S * p) q ≤ S
          · rw [Nat.min_eq_left hmin]; exact hSp_le
          · rw [Nat.min_eq_right (le_of_not_ge hmin), div_self (ne_of_gt hS)]; exact le_of_lt hu1
        have huHi_le_S : uHi ≤ S := Nat.min_le_right _ _
        let xLo : ℝ := (uLo : ℝ) / (S : ℝ)
        let xHi : ℝ := (uHi : ℝ) / (S : ℝ)
        have hxLo0 : 0 ≤ xLo := div_nonneg (Nat.cast_nonneg _) (le_of_lt hS)
        have hxLo1 : xLo ≤ 1 := (div_le_one hS).mpr (Nat.cast_le.mpr huLo_le_S)
        have hxHi0 : 0 ≤ xHi := div_nonneg (Nat.cast_nonneg _) (le_of_lt hS)
        have hxHi1 : xHi ≤ 1 := (div_le_one hS).mpr (Nat.cast_le.mpr huHi_le_S)
        have hu2Lo_le : (u2Lo : ℝ) / (S : ℝ) ≤ xLo ^ 2 := by
          have hd := natDiv_le_real (uLo * uLo) S hS_nat
          calc (u2Lo : ℝ) / (S : ℝ)
              ≤ (((uLo * uLo : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hd (le_of_lt hS)
            _ = xLo ^ 2 := by push_cast; dsimp [xLo]; ring
        have hfLo_le : (fLo : ℝ) / (S : ℝ) ≤ fCub xLo := by
          have hd := natDiv_le_real (u2Lo * (S - uLo)) S hS_nat
          have hsub : ((S - uLo : ℕ) : ℝ) = (S : ℝ) * (1 - xLo) := by
            rw [Nat.cast_sub huLo_le_S]; dsimp [xLo]; field_simp [ne_of_gt hS]
          calc (fLo : ℝ) / (S : ℝ)
              ≤ (((u2Lo * (S - uLo) : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hd (le_of_lt hS)
            _ = ((u2Lo : ℝ) / (S : ℝ)) * (1 - xLo) := by push_cast [hsub]; field_simp [ne_of_gt hS]
            _ ≤ xLo ^ 2 * (1 - xLo) := mul_le_mul_of_nonneg_right hu2Lo_le (by linarith)
            _ = fCub xLo := rfl
        have hkLo_le : (kLo : ℝ) / (S : ℝ) ≤ Kcub ((p : ℝ) / (q : ℝ)) ((p : ℝ) / (q : ℝ)) := by
          have hd := natDiv_le_real (fLo * fLo) S hS_nat
          have hsq : (((fLo * fLo) / S : ℕ) : ℝ) / (S : ℝ) ≤ fCub xLo ^ 2 := by
            calc (((fLo * fLo) / S : ℕ) : ℝ) / (S : ℝ)
                ≤ (((fLo * fLo : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hd (le_of_lt hS)
              _ = ((fLo : ℝ) / (S : ℝ)) ^ 2 := by push_cast; ring
              _ ≤ fCub xLo ^ 2 := sq_le_sq' (by linarith [div_nonneg (Nat.cast_nonneg fLo) (le_of_lt hS), fCub_nonneg hxLo0 hxLo1]) hfLo_le
          have hkLo_xLo : (kLo : ℝ) / (S : ℝ) ≤ Kcub xLo xLo := by
            dsimp [kLo]; push_cast; rw [add_div]
            unfold Kcub; nlinarith
          exact le_trans hkLo_xLo (Kcub_diag_mono hxLo0 huLo_le (le_of_lt hu1))
        have hu2Hi_ge : xHi ^ 2 ≤ (u2Hi : ℝ) / (S : ℝ) := by
          have hc := real_le_cnat (uHi * uHi) S hS_nat
          calc xHi ^ 2 = (((uHi * uHi : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; dsimp [xHi]; ring
            _ ≤ (u2Hi : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hc (le_of_lt hS)
        have hfHi_ge : fCub xHi ≤ (fHi : ℝ) / (S : ℝ) := by
          have hc := real_le_cnat (u2Hi * (S - uHi)) S hS_nat
          have hsub : ((S - uHi : ℕ) : ℝ) = (S : ℝ) * (1 - xHi) := by
            rw [Nat.cast_sub huHi_le_S]; dsimp [xHi]; field_simp [ne_of_gt hS]
          calc fCub xHi = xHi ^ 2 * (1 - xHi) := rfl
            _ ≤ ((u2Hi : ℝ) / (S : ℝ)) * (1 - xHi) := mul_le_mul_of_nonneg_right hu2Hi_ge (by linarith)
            _ = (((u2Hi * (S - uHi) : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast [hsub]; field_simp [ne_of_gt hS]
            _ ≤ (fHi : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hc (le_of_lt hS)
        have hkHi_ge : Kcub ((p : ℝ) / (q : ℝ)) ((p : ℝ) / (q : ℝ)) ≤ (kHi : ℝ) / (S : ℝ) := by
          have hc := real_le_cnat (fHi * fHi) S hS_nat
          have hsq : fCub xHi ^ 2 ≤ (cnat (fHi * fHi) S : ℝ) / (S : ℝ) := by
            calc fCub xHi ^ 2 ≤ ((fHi : ℝ) / (S : ℝ)) ^ 2 :=
                  sq_le_sq' (by linarith [fCub_nonneg hxHi0 hxHi1]) hfHi_ge
              _ = (((fHi * fHi : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
              _ ≤ (cnat (fHi * fHi) S : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hc (le_of_lt hS)
          have hK_le : Kcub xHi xHi ≤ ((u2Hi + cnat (fHi * fHi) S : ℕ) : ℝ) / (S : ℝ) := by
            push_cast; rw [add_div]; unfold Kcub; nlinarith
          have hkHi_eq : kHi = u2Hi + cnat (fHi * fHi) S := by
            dsimp [kHi] at hkHi_lt ⊢
            exact Nat.min_eq_left (by omega)
          rw [hkHi_eq]
          exact le_trans (Kcub_diag_mono (le_of_lt hu0) huHi_ge hxHi1) hK_le
        have hkLo_lt_S : kLo < S := by
          have h1 : (kLo : ℝ) / (S : ℝ) < 1 :=
            lt_of_le_of_lt hkLo_le (Kcub_lt_one hu0 hu1 hu0 hu1)
          have h2 : (kLo : ℝ) < (S : ℝ) := (div_lt_one hS).mp h1
          exact_mod_cast h2
        have hkHi_pos : 0 < kHi := by
          have h1 : (0 : ℝ) < (kHi : ℝ) / (S : ℝ) :=
            lt_of_lt_of_le (Kcub_pos hu0 (le_of_lt hu1) hu0 (le_of_lt hu1)) hkHi_ge
          have h2 : (0 : ℝ) < (kHi : ℝ) := (div_pos_iff_of_pos_right hS).mp h1
          exact_mod_cast h2
        obtain ⟨haLo, _⟩ := hNat_sound hkLo_pos hkLo_lt_S h1
        obtain ⟨hbLo, _⟩ := hNat_sound hkHi_pos hkHi_lt h2
        have hmin_le : ((min a b : ℕ) : ℝ) / (S : ℝ) ≤
            min (binEnt ((kLo : ℝ) / (S : ℝ))) (binEnt ((kHi : ℝ) / (S : ℝ))) :=
          le_min
            (le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.min_le_left a b)) (le_of_lt hS)) haLo)
            (le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.min_le_right a b)) (le_of_lt hS)) hbLo)
        exact le_trans hmin_le (binEnt_min_le (div_pos (Nat.cast_pos.mpr hkLo_pos) hS)
          hkLo_le hkHi_ge ((div_lt_one hS).mpr (Nat.cast_lt.mpr hkHi_lt)))

end CoreDefs

/- ### Section 2: Global Log-Supermodularity of $h(K(u, v))$ (Inequality #1) -/

section LogSupermod

inductive Tree1D
  | leaf
  | split (p q : ℕ) (lo hi : Tree1D)

def b1Ok (k0p k0q k1p k1q : ℕ) : Bool :=
  match hNat k0p k0q, hNat k1p k1q,
        (if 2 * k1p < k1q then logPosNat (k1q - k1p) k1p else some (0, 0)),
        logPosNat (k0q - k0p) k0p with
  | some (hlo, _), some (_, hhi), some (hplo, _), some (_, hphi) =>
    let tLhs := (hplo * hplo) / S
    let tRhs := cnat (hhi * hphi) S
    let lhs := 2 * k1q * (k0p * (k0q - k0p) * tLhs + k0q * k0q * hlo)
    let rhs := k0q * (k0q - k0p) * (2 * k1q + 3 * k1p) * tRhs
    decide (lhs > rhs)
  | _, _, _, _ => false

def checkB1 (t : Tree1D) (k0p k0q k1p k1q : ℕ) : Bool :=
  match t with
  | .leaf => b1Ok k0p k0q k1p k1q
  | .split mp mq lo hi =>
    decide (0 < mq ∧ k0p * mq < mp * k0q ∧ mp * k1q < k1p * mq) &&
      checkB1 lo k0p k0q mp mq && checkB1 hi mp mq k1p k1q

def b1Cert : Tree1D := (.split 4 179 (.split 1 200 (.split 1 447 (.split 1 669 (.split 1 802 (.split 1 890 (.split 1 942 (.split 1 970 (.split 1 985 (.split 1 992 .leaf .leaf) (.split 1 977 .leaf .leaf)) (.split 1 956 .leaf .leaf)) (.split 1 915 (.split 1 928 .leaf .leaf) (.split 1 902 .leaf .leaf))) (.split 1 844 (.split 1 866 (.split 1 878 .leaf .leaf) (.split 1 855 .leaf .leaf)) (.split 1 822 (.split 1 833 .leaf .leaf) (.split 1 812 .leaf .leaf)))) (.split 1 729 (.split 1 764 (.split 1 783 (.split 1 792 .leaf .leaf) (.split 1 773 .leaf .leaf)) (.split 1 746 (.split 1 755 .leaf .leaf) (.split 1 737 .leaf .leaf))) (.split 1 698 (.split 1 713 (.split 1 721 .leaf .leaf) (.split 1 705 .leaf .leaf)) (.split 1 683 (.split 1 690 .leaf .leaf) (.split 1 676 .leaf .leaf))))) (.split 1 536 (.split 1 595 (.split 1 630 (.split 1 649 (.split 1 659 .leaf .leaf) (.split 1 639 .leaf .leaf)) (.split 1 612 (.split 1 621 .leaf .leaf) (.split 1 603 .leaf .leaf))) (.split 1 564 (.split 1 579 (.split 1 587 .leaf .leaf) (.split 1 571 .leaf .leaf)) (.split 1 550 (.split 1 557 .leaf .leaf) (.split 1 543 .leaf .leaf)))) (.split 2 975 (.split 1 511 (.split 1 523 (.split 1 529 .leaf .leaf) (.split 1 517 .leaf .leaf)) (.split 1 499 (.split 1 505 .leaf .leaf) (.split 1 493 .leaf .leaf))) (.split 2 933 (.split 1 477 (.split 1 482 .leaf .leaf) (.split 2 943 .leaf .leaf)) (.split 2 913 (.split 2 923 .leaf .leaf) (.split 2 903 .leaf .leaf)))))) (.split 1 299 (.split 2 717 (.split 1 398 (.split 1 421 (.split 2 867 (.split 1 440 .leaf .leaf) (.split 1 427 .leaf .leaf)) (.split 1 409 (.split 1 415 .leaf .leaf) (.split 2 807 .leaf .leaf))) (.split 1 377 (.split 1 387 (.split 2 785 .leaf .leaf) (.split 1 382 .leaf .leaf)) (.split 2 735 (.split 1 372 .leaf .leaf) (.split 1 363 .leaf .leaf)))) (.split 1 326 (.split 2 683 (.split 1 350 (.split 1 354 .leaf .leaf) (.split 2 691 .leaf .leaf)) (.split 2 667 (.split 2 675 .leaf .leaf) (.split 3 989 .leaf .leaf))) (.split 1 312 (.split 1 319 (.split 2 645 .leaf .leaf) (.split 2 631 .leaf .leaf)) (.split 3 916 (.split 3 926 .leaf .leaf) (.split 1 302 .leaf .leaf))))) (.split 3 719 (.split 1 266 (.split 2 563 (.split 1 290 (.split 2 589 .leaf .leaf) (.split 3 857 .leaf .leaf)) (.split 2 547 (.split 2 555 .leaf .leaf) (.split 3 809 .leaf .leaf))) (.split 1 252 (.split 3 776 (.split 3 787 .leaf .leaf) (.split 3 766 .leaf .leaf)) (.split 3 737 (.split 4 995 .leaf .leaf) (.split 3 728 .leaf .leaf)))) (.split 1 218 (.split 3 685 (.split 4 935 (.split 3 710 .leaf .leaf) (.split 1 231 .leaf .leaf)) (.split 1 223 (.split 3 677 .leaf .leaf) (.split 2 441 .leaf .leaf))) (.split 3 626 (.split 4 853 (.split 3 647 .leaf .leaf) (.split 1 211 .leaf .leaf)) (.split 4 817 (.split 2 413 .leaf .leaf) (.split 1 202 .leaf .leaf))))))) (.split 2 189 (.split 1 137 (.split 1 163 (.split 1 180 (.split 1 189 (.split 1 194 (.split 1 197 .leaf .leaf) (.split 1 191 .leaf .leaf)) (.split 1 184 (.split 1 186 .leaf .leaf) (.split 1 182 .leaf .leaf))) (.split 1 171 (.split 1 175 (.split 1 177 .leaf .leaf) (.split 1 173 .leaf .leaf)) (.split 1 167 (.split 1 169 .leaf .leaf) (.split 1 165 .leaf .leaf)))) (.split 1 149 (.split 1 156 (.split 1 159 (.split 1 161 .leaf .leaf) .leaf) (.split 1 152 (.split 1 154 .leaf .leaf) .leaf)) (.split 1 143 (.split 1 146 (.split 1 147 .leaf .leaf) (.split 1 144 .leaf .leaf)) (.split 1 140 (.split 1 141 .leaf .leaf) (.split 1 138 .leaf .leaf))))) (.split 1 112 (.split 1 123 (.split 1 130 (.split 1 133 (.split 1 135 .leaf .leaf) (.split 1 131 .leaf .leaf)) (.split 1 126 (.split 1 128 .leaf .leaf) (.split 1 124 .leaf .leaf))) (.split 1 117 (.split 1 120 (.split 1 121 .leaf .leaf) (.split 1 118 .leaf .leaf)) (.split 1 114 (.split 1 115 .leaf .leaf) .leaf))) (.split 1 103 (.split 1 107 (.split 1 109 (.split 1 110 .leaf .leaf) .leaf) (.split 1 105 .leaf .leaf)) (.split 2 197 (.split 1 101 .leaf (.split 2 199 .leaf .leaf)) (.split 2 193 .leaf (.split 2 191 .leaf .leaf)))))) (.split 1 65 (.split 1 77 (.split 1 85 (.split 2 179 (.split 1 92 (.split 1 93 .leaf .leaf) (.split 2 181 .leaf .leaf)) (.split 1 87 (.split 1 88 .leaf .leaf) (.split 1 86 .leaf .leaf))) (.split 1 81 (.split 1 83 (.split 1 84 .leaf .leaf) (.split 1 82 .leaf .leaf)) (.split 1 79 (.split 1 80 .leaf .leaf) (.split 1 78 .leaf .leaf)))) (.split 2 141 (.split 2 147 (.split 1 75 (.split 1 76 .leaf .leaf) .leaf) (.split 1 72 .leaf (.split 1 71 .leaf .leaf))) (.split 2 135 (.split 1 69 (.split 2 139 .leaf .leaf) (.split 1 68 .leaf .leaf)) (.split 3 199 .leaf .leaf)))) (.split 1 53 (.split 3 175 (.split 2 123 (.split 3 190 (.split 1 64 .leaf .leaf) (.split 3 187 .leaf .leaf)) (.split 1 60 (.split 3 182 .leaf .leaf) (.split 1 59 .leaf .leaf))) (.split 2 111 (.split 1 57 (.split 3 173 .leaf .leaf) (.split 3 169 .leaf .leaf)) (.split 3 163 (.split 1 55 .leaf .leaf) (.split 3 161 .leaf .leaf)))) (.split 2 97 (.split 3 152 (.split 3 155 (.split 3 157 .leaf .leaf) .leaf) (.split 2 99 (.split 1 50 .leaf .leaf) .leaf)) (.split 2 93 (.split 2 95 (.split 1 48 .leaf .leaf) (.split 1 47 .leaf .leaf)) (.split 3 137 .leaf .leaf))))))) (.split 13 123 (.split 7 144 (.split 3 91 (.split 5 181 (.split 1 40 (.split 4 169 (.split 2 87 (.split 1 44 .leaf .leaf) (.split 4 171 .leaf .leaf)) (.split 1 41 (.split 3 125 .leaf .leaf) (.split 2 81 .leaf .leaf))) (.split 1 38 (.split 1 39 (.split 2 79 .leaf .leaf) (.split 2 77 .leaf .leaf)) (.split 1 37 (.split 2 75 .leaf .leaf) (.split 5 183 .leaf .leaf)))) (.split 1 33 (.split 2 69 (.split 3 106 (.split 4 143 .leaf .leaf) (.split 1 35 .leaf .leaf)) (.split 4 135 (.split 5 171 .leaf .leaf) (.split 5 167 .leaf .leaf))) (.split 5 158 (.split 4 129 (.split 5 163 .leaf .leaf) (.split 1 32 .leaf .leaf)) (.split 1 31 (.split 3 94 .leaf .leaf) (.split 3 92 .leaf .leaf))))) (.split 2 49 (.split 7 190 (.split 3 86 (.split 2 59 (.split 6 179 .leaf .leaf) (.split 1 29 .leaf .leaf)) (.split 7 195 (.split 4 113 .leaf .leaf) (.split 2 55 .leaf .leaf))) (.split 4 103 (.split 7 185 (.split 5 134 .leaf .leaf) (.split 7 183 .leaf .leaf)) (.split 7 176 (.split 7 178 .leaf .leaf) (.split 6 149 .leaf .leaf)))) (.split 8 179 (.split 5 117 (.split 1 24 (.split 4 97 .leaf .leaf) (.split 7 166 .leaf .leaf)) (.split 8 183 (.split 7 162 .leaf .leaf) (.split 8 181 .leaf .leaf))) (.split 7 150 (.split 9 197 (.split 8 177 .leaf .leaf) (.split 3 65 .leaf .leaf)) (.split 1 21 (.split 9 191 .leaf .leaf) (.split 9 187 .leaf .leaf)))))) (.split 14 195 (.split 5 83 (.split 8 147 (.split 5 97 (.split 1 20 (.split 7 142 .leaf .leaf) (.split 10 197 .leaf .leaf)) (.split 8 151 (.split 8 153 .leaf .leaf) (.split 8 149 .leaf .leaf))) (.split 9 157 (.split 10 179 (.split 7 127 .leaf .leaf) (.split 3 53 .leaf .leaf)) (.split 1 17 (.split 9 155 .leaf .leaf) (.split 5 84 .leaf .leaf)))) (.split 7 106 (.split 6 95 (.split 5 81 (.split 5 82 .leaf .leaf) (.split 1 16 .leaf .leaf)) (.split 2 31 (.split 3 47 .leaf .leaf) (.split 13 199 .leaf .leaf))) (.split 2 29 (.split 11 163 (.split 1 15 .leaf .leaf) (.split 3 44 .leaf .leaf)) (.split 14 199 (.split 11 158 .leaf .leaf) (.split 14 197 .leaf .leaf))))) (.split 15 169 (.split 11 137 (.split 13 171 (.split 13 176 (.split 11 151 .leaf .leaf) (.split 3 40 .leaf .leaf)) (.split 5 64 (.split 1 13 .leaf .leaf) (.split 8 101 .leaf .leaf))) (.split 6 71 (.split 15 182 (.split 7 86 .leaf .leaf) (.split 1 12 .leaf .leaf)) (.split 11 127 (.split 16 187 .leaf .leaf) (.split 5 57 .leaf .leaf)))) (.split 7 72 (.split 4 43 (.split 1 11 (.split 15 167 .leaf .leaf) (.split 8 87 .leaf .leaf)) (.split 2 21 (.split 8 85 .leaf .leaf) (.split 18 187 .leaf .leaf))) (.split 7 69 (.split 15 151 (.split 17 173 .leaf .leaf) (.split 20 199 .leaf .leaf)) (.split 20 193 (.split 4 39 .leaf .leaf) .leaf)))))) (.split 20 87 (.split 12 77 (.split 17 130 (.split 13 110 (.split 15 134 (.split 21 193 (.split 19 177 .leaf .leaf) (.split 17 154 .leaf .leaf)) (.split 13 113 (.split 16 141 .leaf .leaf) (.split 19 163 .leaf .leaf))) (.split 24 193 (.split 4 33 (.split 17 142 .leaf .leaf) (.split 7 57 .leaf .leaf)) (.split 25 196 .leaf .leaf))) (.split 28 195 (.split 24 175 (.split 15 112 .leaf .leaf) (.split 8 57 .leaf .leaf)) (.split 28 187 (.split 11 75 .leaf .leaf) (.split 11 72 .leaf .leaf)))) (.split 27 140 (.split 34 195 (.split 18 109 (.split 13 81 .leaf .leaf) (.split 28 165 .leaf .leaf)) (.split 29 158 .leaf .leaf)) (.split 26 123 (.split 19 94 .leaf .leaf) .leaf))) (.split 20 59 (.split 31 109 (.split 9 35 .leaf .leaf) .leaf) .leaf))))

private theorem b1Cert_ok : checkB1 b1Cert 1 1000 1 2 = true := by decide

lemma b1Ok_sound {k0p k0q k1p k1q : ℕ}
    (hk0p : 0 < k0p) (hk01 : k0p * k1q < k1p * k0q) (hk1h : 2 * k1p ≤ k1q)
    (hok : b1Ok k0p k0q k1p k1q = true) :
    ∀ k : ℝ, (k0p : ℝ) / (k0q : ℝ) ≤ k → k ≤ (k1p : ℝ) / (k1q : ℝ) →
      (1 + (3 / 2) * k) * (1 - k) * binEnt k * Real.log ((1 - k) / k) ≤
        k * (1 - k) * (Real.log ((1 - k) / k)) ^ 2 + binEnt k := by
  have hk1p : 0 < k1p := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hk01
  have hk1q : 0 < k1q := by omega
  have hk0q : 0 < k0q := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hk01
  have hk0_lt_half : 2 * k0p < k0q := by nlinarith
  have hk0q_gt : k0p < k0q := by omega
  have hk1q_gt : k1p < k1q := by omega
  unfold b1Ok at hok
  cases h0 : hNat k0p k0q with
  | none => rw [h0] at hok; simp at hok
  | some v0 =>
    rcases v0 with ⟨hlo, _⟩
    cases h1 : hNat k1p k1q with
    | none => rw [h0, h1] at hok; simp at hok
    | some v1 =>
      rcases v1 with ⟨_, hhi⟩
      cases h2 : (if 2 * k1p < k1q then logPosNat (k1q - k1p) k1p else some (0, 0)) with
      | none => rw [h0, h1, h2] at hok; simp at hok
      | some v2 =>
        rcases v2 with ⟨hplo, _⟩
        cases h3 : logPosNat (k0q - k0p) k0p with
        | none => rw [h0, h1, h2, h3] at hok; simp at hok
        | some v3 =>
          rcases v3 with ⟨_, hphi⟩
          rw [h0, h1, h2, h3] at hok
          dsimp only at hok
          have hineq : k0q * (k0q - k0p) * (2 * k1q + 3 * k1p) * cnat (hhi * hphi) S <
              2 * k1q * (k0p * (k0q - k0p) * ((hplo * hplo) / S) + k0q * k0q * hlo) :=
            of_decide_eq_true hok
          intro k hk0 hk1
          have hk0qR : (0 : ℝ) < (k0q : ℝ) := Nat.cast_pos.mpr hk0q
          have hk1qR : (0 : ℝ) < (k1q : ℝ) := Nat.cast_pos.mpr hk1q
          have hk0_pos : (0 : ℝ) < (k0p : ℝ) / (k0q : ℝ) := div_pos (Nat.cast_pos.mpr hk0p) hk0qR
          have hk1_le : (k1p : ℝ) / (k1q : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hk1qR (by norm_num : (0 : ℝ) < 2)]
            have hk1hR : 2 * (k1p : ℝ) ≤ (k1q : ℝ) := by exact_mod_cast hk1h
            linarith
          have hk_pos : 0 < k := lt_of_lt_of_le hk0_pos hk0
          have hk_half : k ≤ 1 / 2 := le_trans hk1 hk1_le
          obtain ⟨hhlo, _⟩ := hNat_sound hk0p hk0q_gt h0
          obtain ⟨_, hhhi⟩ := hNat_sound hk1p hk1q_gt h1
          have hbin_lo : (hlo : ℝ) / (S : ℝ) ≤ binEnt k :=
            le_trans hhlo (binEnt_mono_left hk0_pos hk0 hk_half)
          have hbin_hi : binEnt k ≤ (hhi : ℝ) / (S : ℝ) :=
            le_trans (binEnt_mono_left hk_pos hk1 hk1_le) hhhi
          have hlog_nonneg : 0 ≤ Real.log ((1 - k) / k) :=
            Real.log_nonneg ((one_le_div hk_pos).mpr (by linarith))
          have hlog_lo : (hplo : ℝ) / (S : ℝ) ≤ Real.log ((1 - k) / k) := by
            by_cases hlt2 : 2 * k1p < k1q
            · rw [if_pos hlt2] at h2
              obtain ⟨hl, _⟩ := logPosNat_sound hk1p (by omega) h2
              have hsub : ((k1q - k1p : ℕ) : ℝ) / (k1p : ℝ) =
                  (1 - (k1p : ℝ) / (k1q : ℝ)) / ((k1p : ℝ) / (k1q : ℝ)) := by
                rw [Nat.cast_sub (le_of_lt hk1q_gt)]
                field_simp [ne_of_gt hk1qR, ne_of_gt (Nat.cast_pos.mpr hk1p)]
              have hmono : (1 - (k1p : ℝ) / (k1q : ℝ)) / ((k1p : ℝ) / (k1q : ℝ)) ≤ (1 - k) / k := by
                rw [div_le_div_iff₀ (div_pos (Nat.cast_pos.mpr hk1p) hk1qR) hk_pos]
                linarith
              calc (hplo : ℝ) / (S : ℝ)
                  ≤ Real.log (((k1q - k1p : ℕ) : ℝ) / (k1p : ℝ)) := hl
                _ = Real.log ((1 - (k1p : ℝ) / (k1q : ℝ)) / ((k1p : ℝ) / (k1q : ℝ))) := by rw [hsub]
                _ ≤ Real.log ((1 - k) / k) :=
                    Real.log_le_log (div_pos (by linarith) (div_pos (Nat.cast_pos.mpr hk1p) hk1qR)) hmono
            · rw [if_neg hlt2] at h2
              injection h2 with hp; have : hplo = 0 := (Prod.mk.inj hp).1.symm
              rw [this]; simpa using hlog_nonneg
          have hlog_hi : Real.log ((1 - k) / k) ≤ (hphi : ℝ) / (S : ℝ) := by
            obtain ⟨_, hu⟩ := logPosNat_sound hk0p (by omega) h3
            have hsub : ((k0q - k0p : ℕ) : ℝ) / (k0p : ℝ) =
                (1 - (k0p : ℝ) / (k0q : ℝ)) / ((k0p : ℝ) / (k0q : ℝ)) := by
              rw [Nat.cast_sub (le_of_lt hk0q_gt)]
              field_simp [ne_of_gt hk0qR, ne_of_gt (Nat.cast_pos.mpr hk0p)]
            have hmono : (1 - k) / k ≤ (1 - (k0p : ℝ) / (k0q : ℝ)) / ((k0p : ℝ) / (k0q : ℝ)) := by
              rw [div_le_div_iff₀ hk_pos hk0_pos]; linarith
            calc Real.log ((1 - k) / k)
                ≤ Real.log ((1 - (k0p : ℝ) / (k0q : ℝ)) / ((k0p : ℝ) / (k0q : ℝ))) :=
                  Real.log_le_log (div_pos (by linarith) hk_pos) hmono
              _ = Real.log (((k0q - k0p : ℕ) : ℝ) / (k0p : ℝ)) := by rw [hsub]
              _ ≤ (hphi : ℝ) / (S : ℝ) := hu
          have hk1m_lo : ((k0p : ℝ) / (k0q : ℝ)) * (1 - (k0p : ℝ) / (k0q : ℝ)) ≤ k * (1 - k) := by
            have : k * (1 - k) - ((k0p : ℝ) / (k0q : ℝ)) * (1 - (k0p : ℝ) / (k0q : ℝ)) =
                (k - (k0p : ℝ) / (k0q : ℝ)) * (1 - k - (k0p : ℝ) / (k0q : ℝ)) := by ring
            nlinarith
          have htLhs : (((hplo * hplo) / S : ℕ) : ℝ) / (S : ℝ) ≤ (Real.log ((1 - k) / k)) ^ 2 := by
            have hd := natDiv_le_real (hplo * hplo) S (by unfold S; omega)
            calc (((hplo * hplo) / S : ℕ) : ℝ) / (S : ℝ)
                ≤ (((hplo * hplo : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) :=
                  div_le_div_of_nonneg_right hd (le_of_lt S_pos)
              _ = ((hplo : ℝ) / (S : ℝ)) ^ 2 := by push_cast; ring
              _ ≤ (Real.log ((1 - k) / k)) ^ 2 :=
                  sq_le_sq' (by linarith [div_nonneg (Nat.cast_nonneg hplo) (le_of_lt S_pos)]) hlog_lo
          have htRhs : binEnt k * Real.log ((1 - k) / k) ≤ (cnat (hhi * hphi) S : ℝ) / (S : ℝ) := by
            have hc := real_le_cnat (hhi * hphi) S (by unfold S; omega)
            calc binEnt k * Real.log ((1 - k) / k)
                ≤ ((hhi : ℝ) / (S : ℝ)) * ((hphi : ℝ) / (S : ℝ)) :=
                  mul_le_mul hbin_hi hlog_hi hlog_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos))
              _ = (((hhi * hphi : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
              _ ≤ (cnat (hhi * hphi) S : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hc (le_of_lt S_pos)
          have hsub0 : ((k0q - k0p : ℕ) : ℝ) = (k0q : ℝ) - (k0p : ℝ) := Nat.cast_sub (le_of_lt hk0q_gt)
          have hineqR : ((k0q : ℝ) * ((k0q : ℝ) - (k0p : ℝ)) * (2 * (k1q : ℝ) + 3 * (k1p : ℝ)) *
                (cnat (hhi * hphi) S : ℝ)) ≤
              (2 * (k1q : ℝ) * ((k0p : ℝ) * ((k0q : ℝ) - (k0p : ℝ)) * (((hplo * hplo) / S : ℕ) : ℝ) +
                (k0q : ℝ) * (k0q : ℝ) * (hlo : ℝ))) := by
            have hR : ((k0q * (k0q - k0p) * (2 * k1q + 3 * k1p) * cnat (hhi * hphi) S : ℕ) : ℝ) ≤
                ((2 * k1q * (k0p * (k0q - k0p) * ((hplo * hplo) / S) + k0q * k0q * hlo) : ℕ) : ℝ) :=
              Nat.cast_le.mpr (le_of_lt hineq)
            push_cast [hsub0] at hR
            linarith
          have hscale : (1 + (3 / 2) * ((k1p : ℝ) / (k1q : ℝ))) * (1 - (k0p : ℝ) / (k0q : ℝ)) *
              ((cnat (hhi * hphi) S : ℝ) / (S : ℝ)) ≤
              ((k0p : ℝ) / (k0q : ℝ)) * (1 - (k0p : ℝ) / (k0q : ℝ)) *
                ((((hplo * hplo) / S : ℕ) : ℝ) / (S : ℝ)) + (hlo : ℝ) / (S : ℝ) := by
            have hden : (0 : ℝ) < 2 * (k1q : ℝ) * (k0q : ℝ) ^ 2 * (S : ℝ) :=
              mul_pos (mul_pos (mul_pos (by norm_num) hk1qR) (sq_pos_of_pos hk0qR)) S_pos
            rw [← mul_le_mul_iff_left₀ hden]
            have hl : 2 * (k1q : ℝ) * (k0q : ℝ) ^ 2 * (S : ℝ) *
                ((1 + (3 / 2) * ((k1p : ℝ) / (k1q : ℝ))) * (1 - (k0p : ℝ) / (k0q : ℝ)) *
                  ((cnat (hhi * hphi) S : ℝ) / (S : ℝ))) =
                (k0q : ℝ) * ((k0q : ℝ) - (k0p : ℝ)) * (2 * (k1q : ℝ) + 3 * (k1p : ℝ)) *
                  (cnat (hhi * hphi) S : ℝ) := by
              field_simp [ne_of_gt hk0qR, ne_of_gt hk1qR, ne_of_gt S_pos]
            have hr : 2 * (k1q : ℝ) * (k0q : ℝ) ^ 2 * (S : ℝ) *
                (((k0p : ℝ) / (k0q : ℝ)) * (1 - (k0p : ℝ) / (k0q : ℝ)) *
                  ((((hplo * hplo) / S : ℕ) : ℝ) / (S : ℝ)) + (hlo : ℝ) / (S : ℝ)) =
                2 * (k1q : ℝ) * ((k0p : ℝ) * ((k0q : ℝ) - (k0p : ℝ)) * (((hplo * hplo) / S : ℕ) : ℝ) +
                  (k0q : ℝ) * (k0q : ℝ) * (hlo : ℝ)) := by
              field_simp [ne_of_gt hk0qR, ne_of_gt hk1qR, ne_of_gt S_pos]
            linarith
          have h1 : (1 + (3 / 2) * k) * (1 - k) ≤
              (1 + (3 / 2) * ((k1p : ℝ) / (k1q : ℝ))) * (1 - (k0p : ℝ) / (k0q : ℝ)) :=
            mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
          have h2 : (1 + (3 / 2) * k) * (1 - k) * (binEnt k * Real.log ((1 - k) / k)) ≤
              (1 + (3 / 2) * ((k1p : ℝ) / (k1q : ℝ))) * (1 - (k0p : ℝ) / (k0q : ℝ)) *
                ((cnat (hhi * hphi) S : ℝ) / (S : ℝ)) :=
            mul_le_mul h1 htRhs (mul_nonneg (binEnt_nonneg (le_of_lt hk_pos) (by linarith)) hlog_nonneg)
              (mul_nonneg (by positivity) (by linarith))
          have h3 : ((k0p : ℝ) / (k0q : ℝ)) * (1 - (k0p : ℝ) / (k0q : ℝ)) *
                ((((hplo * hplo) / S : ℕ) : ℝ) / (S : ℝ)) + (hlo : ℝ) / (S : ℝ) ≤
              k * (1 - k) * (Real.log ((1 - k) / k)) ^ 2 + binEnt k := by
            have hmul := mul_le_mul hk1m_lo htLhs
              (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)) (by nlinarith)
            linarith
          linarith

lemma checkB1_sound : ∀ t k0p k0q k1p k1q,
    0 < k0p → k0p * k1q < k1p * k0q → 2 * k1p ≤ k1q →
    checkB1 t k0p k0q k1p k1q = true →
    ∀ k : ℝ, (k0p : ℝ) / (k0q : ℝ) ≤ k → k ≤ (k1p : ℝ) / (k1q : ℝ) →
      (1 + (3 / 2) * k) * (1 - k) * binEnt k * Real.log ((1 - k) / k) ≤
        k * (1 - k) * (Real.log ((1 - k) / k)) ^ 2 + binEnt k := by
  intro t
  induction t with
  | leaf =>
    intro k0p k0q k1p k1q h1 h2 h3 hok
    exact b1Ok_sound h1 h2 h3 hok
  | split mp mq lo hi ihLo ihHi =>
    intro k0p k0q k1p k1q h1 h2 h3 hok k hk0 hk1
    simp only [checkB1, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hmq, hlt1, hlt2⟩, hlo⟩, hhi⟩ := hok
    have hmp : 0 < mp := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hlt1
    have h2mp : 2 * mp ≤ mq := by
      have hk1p : 0 < k1p := by
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at h2
      have hk1q : 0 < k1q := by omega
      nlinarith only [h3, hlt2, hk1q]
    by_cases hkm : k ≤ (mp : ℝ) / (mq : ℝ)
    · exact ihLo k0p k0q mp mq h1 hlt1 h2mp hlo k hk0 hkm
    · exact ihHi mp mq k1p k1q hmp hlt2 h3 hhi k (le_of_not_ge hkm) hk1

lemma b1_ineq {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    (1 + (3 / 2) * k) * (1 - k) * binEnt k * Real.log ((1 - k) / k) ≤
      k * (1 - k) * (Real.log ((1 - k) / k)) ^ 2 + binEnt k := by
  by_cases hhalf : 1 / 2 ≤ k
  · have hlog : Real.log ((1 - k) / k) ≤ 0 :=
      Real.log_nonpos (le_of_lt (div_pos (by linarith) hk0)) ((div_le_one hk0).mpr (by linarith))
    have hbin : 0 ≤ binEnt k := binEnt_nonneg (le_of_lt hk0) (le_of_lt hk1)
    have hrhs : (1 + (3 / 2) * k) * (1 - k) * binEnt k * Real.log ((1 - k) / k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by nlinarith) hbin) hlog
    have hlhs : 0 ≤ k * (1 - k) * (Real.log ((1 - k) / k)) ^ 2 + binEnt k :=
      add_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _)) hbin
    linarith
  · push Not at hhalf
    by_cases hmid : (1 : ℝ) / 1000 ≤ k
    · exact checkB1_sound b1Cert 1 1000 1 2 (by omega) (by omega) (by omega) b1Cert_ok
        k (by norm_num; exact hmid) (by norm_num; exact le_of_lt hhalf)
    · push Not at hmid
      -- Pure analytic proof on 0 < k < 1/1000 via r = sqrt(sqrt(k))
      let L : ℝ := Real.log ((1 - k) / k)
      let d : ℝ := -Real.log (1 - k)
      have hL0 : 0 < L := Real.log_pos ((one_lt_div hk0).mpr (by linarith))
      have hd_lo : k ≤ d := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 - k by linarith)
        dsimp [d]; linarith
      have hd_hi : d ≤ k / (1 - k) := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 - k)⁻¹ by positivity)
        rw [Real.log_inv] at h1
        have h2 : (1 - k)⁻¹ - 1 = k / (1 - k) := by field_simp [show 1 - k ≠ 0 by linarith]; ring
        dsimp [d]; linarith
      have hbin_eq : binEnt k = k * L + d := by
        rw [binEnt_eq_of_Ioo hk0 hk1]
        dsimp [L, d]
        rw [Real.log_div (by linarith) (ne_of_gt hk0)]
        ring
      let s : ℝ := Real.sqrt k
      let r : ℝ := Real.sqrt s
      have hs0 : 0 < s := Real.sqrt_pos.mpr hk0
      have hr0 : 0 < r := Real.sqrt_pos.mpr hs0
      have hs_sq : s ^ 2 = k := Real.sq_sqrt (le_of_lt hk0)
      have hr_sq : r ^ 2 = s := Real.sq_sqrt (le_of_lt hs0)
      have hr4 : r ^ 4 = k := by calc r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ = s ^ 2 := by rw [hr_sq]
        _ = k := hs_sq
      have hs_le : s ≤ 1 / 31 := by
        have hsq : s ^ 2 ≤ (1 / 31 : ℝ) ^ 2 := by rw [hs_sq]; linarith
        nlinarith only [hsq, hs0]
      have hr_le : r ≤ 1 / 5 := by
        have hsq : r ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by rw [hr_sq]; linarith
        nlinarith only [hsq, hr0]
      have hL_le : L ≤ 4 / r := by
        have h1 : L ≤ Real.log (1 / k) := Real.log_le_log (div_pos (by linarith) hk0)
          (div_le_div_of_nonneg_right (by linarith) (le_of_lt hk0))
        have h2 : Real.log (1 / k) = 4 * Real.log (1 / r) := by
          have : (1 : ℝ) / k = (1 / r) ^ 4 := by rw [div_pow, one_pow, hr4]
          rw [this, Real.log_pow]; norm_num
        have h3 : Real.log (1 / r) ≤ 1 / r - 1 := Real.log_le_sub_one_of_pos (div_pos one_pos hr0)
        have h4 : 4 * (1 / r) = 4 / r := by ring
        linarith only [h1, h2, h3, h4]
      have hkL2 : k * L ^ 2 ≤ 16 / 31 := by
        have h1 : L ^ 2 ≤ (4 / r) ^ 2 := sq_le_sq' (by linarith) hL_le
        have h2 : k * L ^ 2 ≤ r ^ 4 * (4 / r) ^ 2 := by
          rw [← hr4]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : r ^ 4 * (4 / r) ^ 2 = 16 * r ^ 2 := by field_simp [ne_of_gt hr0]; ring
        rw [h3, hr_sq] at h2
        linarith
      have hkL : k * L ≤ 4 / 155 := by
        have h1 : k * L ≤ r ^ 4 * (4 / r) := by
          rw [← hr4]; exact mul_le_mul_of_nonneg_left hL_le (by positivity)
        have h2 : r ^ 4 * (4 / r) = 4 * r ^ 2 * r := by field_simp [ne_of_gt hr0]
        rw [h2, hr_sq] at h1
        have h3 : 4 * s * r ≤ 4 * (1 / 31) * (1 / 5) :=
          mul_le_mul (by linarith) hr_le (le_of_lt hr0) (by norm_num)
        linarith
      have hdk : d - k ≤ k ^ 2 / (1 - k) := by
        have : k / (1 - k) - k = k ^ 2 / (1 - k) := by field_simp [show 1 - k ≠ 0 by linarith]; ring
        linarith
      have h1k_lo : (999 : ℝ) / 1000 ≤ 1 - k := by linarith
      have hd_mul_L : (d - k) * L ≤ (1000 / 999) * k * (k * L) := by
        have h1 : (d - k) * L ≤ (k ^ 2 / (1 - k)) * L := mul_le_mul_of_nonneg_right hdk (le_of_lt hL0)
        have h2 : k ^ 2 / (1 - k) ≤ (1000 / 999) * k ^ 2 := by
          rw [div_le_iff₀ (show 0 < 1 - k by linarith)]
          nlinarith only [h1k_lo, sq_nonneg k]
        have h3 : (k ^ 2 / (1 - k)) * L ≤ ((1000 / 999) * k ^ 2) * L :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt hL0)
        linarith
      have hdL_bound : d * L ≤ (1000 / 999) * (k * L) := by
        have h1 : d ≤ (1000 / 999) * k := by
          have : k / (1 - k) ≤ (1000 / 999) * k := by
            rw [div_le_iff₀ (show 0 < 1 - k by linarith)]; nlinarith only [h1k_lo, hk0]
          linarith
        nlinarith only [h1, hL0]
      have hdiff_id :
          (k * (1 - k) * L ^ 2 + (k * L + d)) - (1 + (3 / 2) * k) * (1 - k) * (k * L + d) * L =
          d - (3 / 2) * k * (k * L ^ 2) + (3 / 2) * k ^ 3 * L ^ 2 - (d - k) * L -
            (1 / 2) * k * (d * L) + (3 / 2) * k ^ 2 * (d * L) := by ring
      rw [hbin_eq]
      have hterm1 : (3 / 2) * k * (k * L ^ 2) ≤ (24 / 31) * k := by nlinarith only [hk0, hkL2]
      have hterm2 : (d - k) * L ≤ (1000 / 999) * (4 / 155) * k := by nlinarith only [hk0, hkL, hd_mul_L]
      have hterm3 : (1 / 2) * k * (d * L) ≤ (1 / 2) * (1000 / 999) * (4 / 155) * k := by
        nlinarith only [hk0, hkL, hdL_bound]
      have hpos3 : 0 ≤ (3 / 2) * k ^ 3 * L ^ 2 := by positivity
      have hpos4 : 0 ≤ (3 / 2) * k ^ 2 * (d * L) := by
        have : 0 ≤ d := le_trans (le_of_lt hk0) hd_lo
        positivity
      linarith only [hdiff_id, hd_lo, hterm1, hterm2, hterm3, hpos3, hpos4, hk0]

lemma poly_mixed_nonneg {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let K := Kcub x y
    let Kx := y * (1 + x * (2 - 3 * x) * (y * (1 - y)))
    let Ky := x * (1 + y * (2 - 3 * y) * (x * (1 - x)))
    let Kxy := 1 + x * (2 - 3 * x) * (y * (2 - 3 * y))
    K * Kxy ≤ (1 + (3 / 2) * K) * Kx * Ky := by
  dsimp only
  let a := x * (1 - x)
  let b := y * (1 - y)
  let ap := x * (2 - 3 * x)
  let bp := y * (2 - 3 * y)
  have hid : (1 + (3 / 2) * Kcub x y) * (y * (1 + ap * b)) * (x * (1 + a * bp)) -
      Kcub x y * (1 + ap * bp) =
      (x * y) ^ 2 * ((3 / 2) * (1 + a * b) * (1 + ap * b) * (1 + a * bp) -
        (1 - 2 * x) * (1 - 2 * y)) := by
    unfold Kcub fCub; dsimp only [a, b, ap, bp]; ring
  suffices h : (1 - 2 * x) * (1 - 2 * y) ≤ (3 / 2) * (1 + a * b) * (1 + ap * b) * (1 + a * bp) by
    have : 0 ≤ (x * y) ^ 2 * ((3 / 2) * (1 + a * b) * (1 + ap * b) * (1 + a * bp) -
        (1 - 2 * x) * (1 - 2 * y)) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith only [hid, this]
  have ha0 : 0 ≤ a := mul_nonneg hx0 (by linarith)
  have hb0 : 0 ≤ b := mul_nonneg hy0 (by linarith)
  have ha4 : a ≤ 1 / 4 := by dsimp [a]; nlinarith only [sq_nonneg (x - 1 / 2)]
  have hb4 : b ≤ 1 / 4 := by dsimp [b]; nlinarith only [sq_nonneg (y - 1 / 2)]
  have hap_ge : -1 ≤ ap := by dsimp [ap]; nlinarith only [hx0, hx1]
  have hbp_ge : -1 ≤ bp := by dsimp [bp]; nlinarith only [hy0, hy1]
  have h1ab : 1 ≤ 1 + a * b := by nlinarith only [ha0, hb0]
  have h1apb : 3 / 4 ≤ 1 + ap * b := by nlinarith only [hap_ge, hb0, hb4]
  have h1abp : 3 / 4 ≤ 1 + a * bp := by nlinarith only [hbp_ge, ha0, ha4]
  by_cases hneg : (1 - 2 * x) * (1 - 2 * y) ≤ 0
  · have hpos : 0 ≤ (3 / 2) * (1 + a * b) * (1 + ap * b) * (1 + a * bp) := by
      have h1 : 0 ≤ (3 / 2) * (1 + a * b) := by linarith
      have h2 : 0 ≤ (3 / 2) * (1 + a * b) * (1 + ap * b) := mul_nonneg h1 (by linarith)
      exact mul_nonneg h2 (by linarith)
    linarith only [hneg, hpos]
  push Not at hneg
  by_cases hx2 : x ≤ 1 / 2
  · have hy2 : y ≤ 1 / 2 := by nlinarith only [hx2, hneg]
    have hap0 : 0 ≤ ap := by dsimp [ap]; nlinarith only [hx0, hx2]
    have hbp0 : 0 ≤ bp := by dsimp [bp]; nlinarith only [hy0, hy2]
    have hA : 1 ≤ 1 + ap * b := by nlinarith only [hap0, hb0]
    have hB : 1 ≤ 1 + a * bp := by nlinarith only [hbp0, ha0]
    have h12 : 1 ≤ (1 + a * b) * (1 + ap * b) := one_le_mul_of_one_le_of_one_le h1ab hA
    have h123 : 1 ≤ (1 + a * b) * (1 + ap * b) * (1 + a * bp) := one_le_mul_of_one_le_of_one_le h12 hB
    have hrhs : (1 - 2 * x) * (1 - 2 * y) ≤ 1 := by nlinarith only [hx0, hx2, hy0, hy2]
    have hmul : (3 / 2) * (1 + a * b) * (1 + ap * b) * (1 + a * bp) =
        (3 / 2) * ((1 + a * b) * (1 + ap * b) * (1 + a * bp)) := by ring
    linarith only [hmul, h123, hrhs]
  · push Not at hx2
    have hy2 : 1 / 2 < y := by nlinarith only [hx2, hneg]
    by_cases hx3 : x ≤ 2 / 3
    · have hap0 : 0 ≤ ap := by dsimp [ap]; nlinarith only [hx0, hx3]
      have hA : 1 ≤ 1 + ap * b := by nlinarith only [hap0, hb0]
      have h12 : 1 ≤ (1 + a * b) * (1 + ap * b) := one_le_mul_of_one_le_of_one_le h1ab hA
      have h123 : 3 / 4 ≤ (1 + a * b) * (1 + ap * b) * (1 + a * bp) := by nlinarith only [h12, h1abp]
      have hrhs : (1 - 2 * x) * (1 - 2 * y) ≤ 1 := by nlinarith only [hx2, hx1, hy2, hy1]
      have hmul : (3 / 2) * (1 + a * b) * (1 + ap * b) * (1 + a * bp) =
          (3 / 2) * ((1 + a * b) * (1 + ap * b) * (1 + a * bp)) := by ring
      linarith only [hmul, h123, hrhs]
    by_cases hy3 : y ≤ 2 / 3
    · have hbp0 : 0 ≤ bp := by dsimp [bp]; nlinarith only [hy0, hy3]
      have hB : 1 ≤ 1 + a * bp := by nlinarith only [hbp0, ha0]
      have h12 : 1 ≤ (1 + a * b) * (1 + a * bp) := one_le_mul_of_one_le_of_one_le h1ab hB
      have h123 : 3 / 4 ≤ (1 + a * b) * (1 + a * bp) * (1 + ap * b) := by nlinarith only [h12, h1apb]
      have hrhs : (1 - 2 * x) * (1 - 2 * y) ≤ 1 := by nlinarith only [hx2, hx1, hy2, hy1]
      have hmul : (3 / 2) * (1 + a * b) * (1 + ap * b) * (1 + a * bp) =
          (3 / 2) * ((1 + a * b) * (1 + a * bp) * (1 + ap * b)) := by ring
      linarith only [hmul, h123, hrhs]
    push Not at hx3 hy3
    let p := 1 - x
    let q := 1 - y
    have hp0 : 0 ≤ p := by dsimp [p]; linarith
    have hp3 : p ≤ 1 / 3 := by dsimp [p]; linarith
    have hq0 : 0 ≤ q := by dsimp [q]; linarith
    have hq3 : q ≤ 1 / 3 := by dsimp [q]; linarith
    have hA : 1 - 2 * q ≤ 1 + ap * b := by
      have hidA : ap * b = -((1 - p) * (1 - 3 * p) * (1 - q)) * q := by dsimp [ap, b, p, q]; ring
      have h12 : (1 - p) * (1 - 3 * p) ≤ 1 := by nlinarith only [hp0, hp3]
      have h12_0 : 0 ≤ (1 - p) * (1 - 3 * p) := mul_nonneg (by linarith) (by linarith)
      have hle : (1 - p) * (1 - 3 * p) * (1 - q) ≤ 1 := by nlinarith only [h12, h12_0, hq0, hq3]
      nlinarith only [hidA, hle, hq0]
    have hB : 1 - 2 * p ≤ 1 + a * bp := by
      have hidB : a * bp = -((1 - q) * (1 - 3 * q) * (1 - p)) * p := by dsimp [a, bp, p, q]; ring
      have h12 : (1 - q) * (1 - 3 * q) ≤ 1 := by nlinarith only [hq0, hq3]
      have h12_0 : 0 ≤ (1 - q) * (1 - 3 * q) := mul_nonneg (by linarith) (by linarith)
      have hle : (1 - q) * (1 - 3 * q) * (1 - p) ≤ 1 := by nlinarith only [h12, h12_0, hp0, hp3]
      nlinarith only [hidB, hle, hp0]
    have hprod1 : (1 - 2 * q) * (1 - 2 * p) ≤ (1 + ap * b) * (1 + a * bp) :=
      mul_le_mul hA hB (by linarith) (by linarith)
    have hrhs_nn : 0 ≤ (1 - 2 * q) * (1 - 2 * p) := mul_nonneg (by linarith) (by linarith)
    have hprod2 : (1 - 2 * q) * (1 - 2 * p) ≤ (1 + a * b) * ((1 + ap * b) * (1 + a * bp)) :=
      le_trans hprod1 (le_mul_of_one_le_left (le_trans hrhs_nn hprod1) h1ab)
    have hrhs_eq : (1 - 2 * x) * (1 - 2 * y) = (1 - 2 * q) * (1 - 2 * p) := by
      dsimp [p, q]; ring
    have hmul : (3 / 2) * (1 + a * b) * (1 + ap * b) * (1 + a * bp) =
        (3 / 2) * ((1 + a * b) * ((1 + ap * b) * (1 + a * bp))) := by ring
    linarith only [hrhs_eq, hrhs_nn, hprod2, hmul]

lemma ineq1_log_supermod {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) ≤ binEnt (Kcub u v) := by
  by_cases hbd : u = 0 ∨ v = 0 ∨ u = 1 ∨ v = 1
  · rcases hbd with rfl | rfl | rfl | rfl
    · rw [Kcub_zero_left, binEnt_zero, zero_mul, Real.sqrt_zero]
      exact binEnt_nonneg (by rw [Kcub_zero_left]) (by rw [Kcub_zero_left]; norm_num)
    · rw [Kcub_zero_left, binEnt_zero, mul_zero, Real.sqrt_zero]
      rw [Kcub_symm, Kcub_zero_left, binEnt_zero]
    · rw [Kcub_one_left, binEnt_one, zero_mul, Real.sqrt_zero, Kcub_one_left]
      exact binEnt_nonneg hv0 hv1
    · rw [Kcub_one_left, binEnt_one, mul_zero, Real.sqrt_zero, Kcub_symm, Kcub_one_left]
      exact binEnt_nonneg hu0 hu1
  push Not at hbd
  obtain ⟨hu_ne0, hv_ne0, hu_ne1, hv_ne1⟩ := hbd
  have hu0' : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_ne0)
  have hu1' : u < 1 := lt_of_le_of_ne hu1 hu_ne1
  have hv0' : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv_ne0)
  have hv1' : v < 1 := lt_of_le_of_ne hv1 hv_ne1
  suffices hsym : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      Real.sqrt (binEnt (Kcub a a) * binEnt (Kcub b b)) ≤ binEnt (Kcub a b) by
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact hsym u v hu0' hlt hv1'
    · rw [Real.sqrt_mul_self (binEnt_nonneg (le_of_lt (Kcub_pos hu0' hu1 hu0' hu1))
        (Kcub_le_one hu0 hu1 hu0 hu1))]
    · rw [mul_comm (binEnt (Kcub u u)), Kcub_symm u v]; exact hsym v u hv0' hgt hu1'
  intro a b ha0 hab hb1
  -- Show Φ(t) = log(h(K(t, b))) - log(h(K(t, a))) is antitone on [a, b]
  let Kx : ℝ → ℝ → ℝ := fun x y => y * (1 + x * (2 - 3 * x) * (y * (1 - y)))
  let Ky : ℝ → ℝ → ℝ := fun x y => x * (1 + y * (2 - 3 * y) * (x * (1 - x)))
  let Kxy : ℝ → ℝ → ℝ := fun x y => 1 + x * (2 - 3 * x) * (y * (2 - 3 * y))
  have hK_deriv_x : ∀ x y, HasDerivAt (fun t => Kcub t y) (Kx x y) x := fun x y => by
    have heq : (fun t => Kcub t y) = fun t => t * y + (t ^ 2 - t ^ 3) * fCub y := by
      ext t; unfold Kcub fCub; ring
    rw [heq]
    have h1 : HasDerivAt (fun t => t * y) (1 * y) x := (hasDerivAt_id x).mul_const y
    have h2 : HasDerivAt (fun t => t ^ 2 - t ^ 3) (2 * x - 3 * x ^ 2) x := by
      have ha : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have hb : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
      exact ha.sub hb
    have hsum := h1.add (h2.mul_const (fCub y))
    have hd_eq : 1 * y + (2 * x - 3 * x ^ 2) * fCub y = Kx x y := by
      dsimp [Kx]; unfold fCub; ring
    rwa [hd_eq] at hsum
  have hK_deriv_y : ∀ x y, HasDerivAt (fun s => Kcub x s) (Ky x y) y := fun x y => by
    have heq : (fun s => Kcub x s) = fun s => Kcub s x := by ext s; exact Kcub_symm x s
    rw [heq]
    convert hK_deriv_x y x using 1
  have hKx_deriv_y : ∀ x y, HasDerivAt (fun s => Kx x s) (Kxy x y) y := fun x y => by
    have heq : (fun s => Kx x s) = fun s => s + x * (2 - 3 * x) * (s ^ 2 - s ^ 3) := by
      ext s; dsimp [Kx]; ring
    rw [heq]
    have h1 : HasDerivAt (fun s : ℝ => s) 1 y := hasDerivAt_id y
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 - s ^ 3) (2 * y - 3 * y ^ 2) y := by
      have ha : HasDerivAt (fun s : ℝ => s ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      have hb : HasDerivAt (fun s : ℝ => s ^ 3) (3 * y ^ 2) y := by simpa using hasDerivAt_pow 3 y
      exact ha.sub hb
    have hsum := h1.add (h2.const_mul (x * (2 - 3 * x)))
    have hd_eq : 1 + x * (2 - 3 * x) * (2 * y - 3 * y ^ 2) = Kxy x y := by
      dsimp [Kxy]; ring
    rwa [hd_eq] at hsum
  -- ψ(t, y) = (h'(K(t, y)) / h(K(t, y))) * Kx(t, y) is antitone in y on [a, b]
  let ψ : ℝ → ℝ → ℝ := fun t y =>
    (Real.log ((1 - Kcub t y) / Kcub t y) / binEnt (Kcub t y)) * Kx t y
  have hψ_anti : ∀ t, 0 < t → t < 1 → ψ t b ≤ ψ t a := fun t ht0 ht1 => by
    have hderiv_y : ∀ y ∈ Set.Icc a b,
        HasDerivAt (fun s => ψ t s)
          ((Kxy t y * Real.log ((1 - Kcub t y) / Kcub t y) * binEnt (Kcub t y) -
              Kx t y * Ky t y * (binEnt (Kcub t y) / (Kcub t y * (1 - Kcub t y)) +
                (Real.log ((1 - Kcub t y) / Kcub t y)) ^ 2)) /
            (binEnt (Kcub t y)) ^ 2) y := fun y hy => by
      have hy0 : 0 < y := lt_of_lt_of_le ha0 hy.1
      have hy1 : y < 1 := lt_of_le_of_lt hy.2 hb1
      have hK0 : 0 < Kcub t y := Kcub_pos ht0 (le_of_lt ht1) hy0 (le_of_lt hy1)
      have hK1 : Kcub t y < 1 := Kcub_lt_one ht0 ht1 hy0 hy1
      have hbin0 : 0 < binEnt (Kcub t y) := binEnt_pos hK0 hK1
      have hKy_d : HasDerivAt (fun s => Kcub t s) (Ky t y) y := hK_deriv_y t y
      have hbin_d : HasDerivAt (fun s => binEnt (Kcub t s))
          (Real.log ((1 - Kcub t y) / Kcub t y) * Ky t y) y :=
        (hasDerivAt_binEnt hK0 hK1).comp y hKy_d
      have hhp_d : HasDerivAt (fun s => Real.log ((1 - Kcub t s) / Kcub t s))
          (-(1 / (Kcub t y * (1 - Kcub t y))) * Ky t y) y := by
        have hd0 : HasDerivAt (fun k => Real.log (1 - k) - Real.log k)
            ((1 - Kcub t y)⁻¹ * (-1) - (Kcub t y)⁻¹) (Kcub t y) := by
          have hm1 : HasDerivAt (fun k : ℝ => 1 - k) (-1) (Kcub t y) := by
            simpa using (hasDerivAt_id (Kcub t y)).const_sub (1 : ℝ)
          have ha' : HasDerivAt (fun k => Real.log (1 - k)) ((1 - Kcub t y)⁻¹ * (-1)) (Kcub t y) :=
            (Real.hasDerivAt_log (ne_of_gt (show 0 < 1 - Kcub t y by linarith))).comp (Kcub t y) hm1
          exact ha'.sub (Real.hasDerivAt_log (ne_of_gt hK0))
        have hd1 : HasDerivAt (fun k => Real.log ((1 - k) / k))
            (-(1 / (Kcub t y * (1 - Kcub t y)))) (Kcub t y) := by
          have hval : (1 - Kcub t y)⁻¹ * (-1) - (Kcub t y)⁻¹ = -(1 / (Kcub t y * (1 - Kcub t y))) := by
            field_simp [ne_of_gt hK0, ne_of_gt (show 0 < 1 - Kcub t y by linarith)]; ring
          rw [hval] at hd0
          refine hd0.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hK0 hK1] with k hk
          exact Real.log_div (by linarith [hk.2]) (ne_of_gt hk.1)
        exact hd1.comp y hKy_d
      have hquot : HasDerivAt (fun s => Real.log ((1 - Kcub t s) / Kcub t s) / binEnt (Kcub t s))
          (((-(1 / (Kcub t y * (1 - Kcub t y))) * Ky t y) * binEnt (Kcub t y) -
              Real.log ((1 - Kcub t y) / Kcub t y) * (Real.log ((1 - Kcub t y) / Kcub t y) * Ky t y)) /
            (binEnt (Kcub t y)) ^ 2) y :=
        hhp_d.div hbin_d (ne_of_gt hbin0)
      have hprod := hquot.mul (hKx_deriv_y t y)
      have hval :
          (((-(1 / (Kcub t y * (1 - Kcub t y))) * Ky t y) * binEnt (Kcub t y) -
              Real.log ((1 - Kcub t y) / Kcub t y) * (Real.log ((1 - Kcub t y) / Kcub t y) * Ky t y)) /
            (binEnt (Kcub t y)) ^ 2) * Kx t y +
          (Real.log ((1 - Kcub t y) / Kcub t y) / binEnt (Kcub t y)) * Kxy t y =
          (Kxy t y * Real.log ((1 - Kcub t y) / Kcub t y) * binEnt (Kcub t y) -
              Kx t y * Ky t y * (binEnt (Kcub t y) / (Kcub t y * (1 - Kcub t y)) +
                (Real.log ((1 - Kcub t y) / Kcub t y)) ^ 2)) /
            (binEnt (Kcub t y)) ^ 2 := by
        field_simp [ne_of_gt hbin0, ne_of_gt hK0, ne_of_gt (show 0 < 1 - Kcub t y by linarith)]
        ring
      rwa [hval] at hprod
    have hcont : ContinuousOn (fun s => ψ t s) (Set.Icc a b) := fun y hy =>
      (hderiv_y y hy).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => ψ t s) _ hab hcont
      (fun y hy => hderiv_y y ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
    have hc0 : 0 < c := lt_trans ha0 hc.1
    have hc1 : c < 1 := lt_trans hc.2 hb1
    have hK0 : 0 < Kcub t c := Kcub_pos ht0 (le_of_lt ht1) hc0 (le_of_lt hc1)
    have hK1 : Kcub t c < 1 := Kcub_lt_one ht0 ht1 hc0 hc1
    have h1K : 0 < 1 - Kcub t c := by linarith
    have hbin0 : 0 < binEnt (Kcub t c) := binEnt_pos hK0 hK1
    have hKx0 : 0 < Kx t c := by
      dsimp [Kx]
      have h1 : -1 ≤ t * (2 - 3 * t) := by nlinarith only [ht0, ht1]
      have h2 : c * (1 - c) ≤ 1 / 4 := by nlinarith only [sq_nonneg (c - 1 / 2)]
      have h3 : 0 < c * (1 - c) := mul_pos hc0 (by linarith)
      have h4 : -1 / 4 ≤ t * (2 - 3 * t) * (c * (1 - c)) := by nlinarith only [h1, h2, h3]
      nlinarith only [hc0, h4]
    have hKy0 : 0 < Ky t c := by
      dsimp [Ky]
      have h1 : -1 ≤ c * (2 - 3 * c) := by nlinarith only [hc0, hc1]
      have h2 : t * (1 - t) ≤ 1 / 4 := by nlinarith only [sq_nonneg (t - 1 / 2)]
      have h3 : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
      have h4 : -1 / 4 ≤ c * (2 - 3 * c) * (t * (1 - t)) := by nlinarith only [h1, h2, h3]
      nlinarith only [ht0, h4]
    have hKxy0 : 0 < Kxy t c := by
      dsimp [Kxy]
      have ht_lo : -1 ≤ t * (2 - 3 * t) := by nlinarith only [ht0, ht1]
      have ht_hi : t * (2 - 3 * t) ≤ 1 / 3 := by nlinarith only [sq_nonneg (t - 1 / 3)]
      have hc_lo : -1 ≤ c * (2 - 3 * c) := by nlinarith only [hc0, hc1]
      have hc_hi : c * (2 - 3 * c) ≤ 1 / 3 := by nlinarith only [sq_nonneg (c - 1 / 3)]
      nlinarith only [ht_lo, ht_hi, hc_lo, hc_hi]
    have hnum_le :
        Kxy t c * Real.log ((1 - Kcub t c) / Kcub t c) * binEnt (Kcub t c) -
          Kx t c * Ky t c * (binEnt (Kcub t c) / (Kcub t c * (1 - Kcub t c)) +
            (Real.log ((1 - Kcub t c) / Kcub t c)) ^ 2) ≤ 0 := by
      have hden_pos : 0 < Kcub t c * (1 - Kcub t c) := mul_pos hK0 (by linarith)
      suffices hscaled :
          Kcub t c * (1 - Kcub t c) *
            (Kxy t c * Real.log ((1 - Kcub t c) / Kcub t c) * binEnt (Kcub t c) -
              Kx t c * Ky t c * (binEnt (Kcub t c) / (Kcub t c * (1 - Kcub t c)) +
                (Real.log ((1 - Kcub t c) / Kcub t c)) ^ 2)) ≤ 0 by
        exact nonpos_of_mul_nonpos_right hscaled hden_pos
      have hrew :
          Kcub t c * (1 - Kcub t c) *
            (Kxy t c * Real.log ((1 - Kcub t c) / Kcub t c) * binEnt (Kcub t c) -
              Kx t c * Ky t c * (binEnt (Kcub t c) / (Kcub t c * (1 - Kcub t c)) +
                (Real.log ((1 - Kcub t c) / Kcub t c)) ^ 2)) =
          Kcub t c * Kxy t c * (1 - Kcub t c) * binEnt (Kcub t c) * Real.log ((1 - Kcub t c) / Kcub t c) -
            Kx t c * Ky t c * (Kcub t c * (1 - Kcub t c) * (Real.log ((1 - Kcub t c) / Kcub t c)) ^ 2 +
              binEnt (Kcub t c)) := by
        field_simp [ne_of_gt hden_pos]; ring
      rw [hrew]
      by_cases hhp : Real.log ((1 - Kcub t c) / Kcub t c) ≤ 0
      · have h1 : Kcub t c * Kxy t c * (1 - Kcub t c) * binEnt (Kcub t c) *
            Real.log ((1 - Kcub t c) / Kcub t c) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hhp
        have h2 : 0 ≤ Kx t c * Ky t c * (Kcub t c * (1 - Kcub t c) *
            (Real.log ((1 - Kcub t c) / Kcub t c)) ^ 2 + binEnt (Kcub t c)) := by positivity
        linarith
      · push Not at hhp
        have hb1 := b1_ineq hK0 hK1
        have hpoly := poly_mixed_nonneg (le_of_lt ht0) (le_of_lt ht1) (le_of_lt hc0) (le_of_lt hc1)
        dsimp only at hpoly
        have h1 : Kx t c * Ky t c * ((1 + (3 / 2) * Kcub t c) * (1 - Kcub t c) *
              binEnt (Kcub t c) * Real.log ((1 - Kcub t c) / Kcub t c)) ≤
            Kx t c * Ky t c * (Kcub t c * (1 - Kcub t c) *
              (Real.log ((1 - Kcub t c) / Kcub t c)) ^ 2 + binEnt (Kcub t c)) :=
          mul_le_mul_of_nonneg_left hb1 (mul_nonneg (le_of_lt hKx0) (le_of_lt hKy0))
        have h2 : Kcub t c * Kxy t c * ((1 - Kcub t c) * binEnt (Kcub t c) *
              Real.log ((1 - Kcub t c) / Kcub t c)) ≤
            (1 + (3 / 2) * Kcub t c) * Kx t c * Ky t c * ((1 - Kcub t c) * binEnt (Kcub t c) *
              Real.log ((1 - Kcub t c) / Kcub t c)) :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
        linarith
    have hderiv_le : (ψ t b - ψ t a) / (b - a) ≤ 0 := by
      rw [← hslope]
      exact div_nonpos_of_nonpos_of_nonneg hnum_le (sq_nonneg _)
    have := mul_nonpos_of_nonpos_of_nonneg hderiv_le (le_of_lt (sub_pos.mpr hab))
    rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hab))] at this
    linarith
  -- Now apply 1D MVT to Φ(t) = log(h(K(t, b))) - log(h(K(t, a))) on [a, b]
  let Φ : ℝ → ℝ := fun t => Real.log (binEnt (Kcub t b)) - Real.log (binEnt (Kcub t a))
  have hΦ_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt Φ (ψ t b - ψ t a) t := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
    have hKa0 : 0 < Kcub t a := Kcub_pos ht0 (le_of_lt ht1) ha0 (le_of_lt (lt_trans hab hb1))
    have hKa1 : Kcub t a < 1 := Kcub_lt_one ht0 ht1 ha0 (lt_trans hab hb1)
    have hKb0 : 0 < Kcub t b := Kcub_pos ht0 (le_of_lt ht1) (lt_trans ha0 hab) (le_of_lt hb1)
    have hKb1 : Kcub t b < 1 := Kcub_lt_one ht0 ht1 (lt_trans ha0 hab) hb1
    have hba : HasDerivAt (fun x => Real.log (binEnt (Kcub x a))) (ψ t a) t := by
      have hd1 := (hasDerivAt_binEnt hKa0 hKa1).comp t (hK_deriv_x t a)
      have hd2 := (Real.hasDerivAt_log (ne_of_gt (binEnt_pos hKa0 hKa1))).comp t hd1
      have hval : (binEnt (Kcub t a))⁻¹ * (Real.log ((1 - Kcub t a) / Kcub t a) * Kx t a) = ψ t a := by
        dsimp [ψ]; ring
      rwa [hval] at hd2
    have hbb : HasDerivAt (fun x => Real.log (binEnt (Kcub x b))) (ψ t b) t := by
      have hd1 := (hasDerivAt_binEnt hKb0 hKb1).comp t (hK_deriv_x t b)
      have hd2 := (Real.hasDerivAt_log (ne_of_gt (binEnt_pos hKb0 hKb1))).comp t hd1
      have hval : (binEnt (Kcub t b))⁻¹ * (Real.log ((1 - Kcub t b) / Kcub t b) * Kx t b) = ψ t b := by
        dsimp [ψ]; ring
      rwa [hval] at hd2
    exact hbb.sub hba
  have hΦ_cont : ContinuousOn Φ (Set.Icc a b) := fun t ht =>
    (hΦ_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ _ hab hΦ_cont
    (fun t ht => hΦ_deriv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  have hΦ_le : Φ b ≤ Φ a := by
    have hneg : (Φ b - Φ a) / (b - a) ≤ 0 := by
      rw [← hslope]
      linarith [hψ_anti c (lt_trans ha0 hc.1) (lt_trans hc.2 hb1)]
    have := mul_nonpos_of_nonpos_of_nonneg hneg (le_of_lt (sub_pos.mpr hab))
    rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hab))] at this
    linarith
  have hKaa : 0 < binEnt (Kcub a a) :=
    binEnt_pos (Kcub_pos ha0 (le_of_lt (lt_trans hab hb1)) ha0 (le_of_lt (lt_trans hab hb1)))
      (Kcub_lt_one ha0 (lt_trans hab hb1) ha0 (lt_trans hab hb1))
  have hKbb : 0 < binEnt (Kcub b b) :=
    binEnt_pos (Kcub_pos (lt_trans ha0 hab) (le_of_lt hb1) (lt_trans ha0 hab) (le_of_lt hb1))
      (Kcub_lt_one (lt_trans ha0 hab) hb1 (lt_trans ha0 hab) hb1)
  have hKab : 0 < binEnt (Kcub a b) :=
    binEnt_pos (Kcub_pos ha0 (le_of_lt (lt_trans hab hb1)) (lt_trans ha0 hab) (le_of_lt hb1))
      (Kcub_lt_one ha0 (lt_trans hab hb1) (lt_trans ha0 hab) hb1)
  dsimp [Φ] at hΦ_le
  rw [Kcub_symm b a] at hΦ_le
  have hlog_sq : Real.log (binEnt (Kcub a a) * binEnt (Kcub b b)) ≤
      Real.log ((binEnt (Kcub a b)) ^ 2) := by
    rw [Real.log_mul (ne_of_gt hKaa) (ne_of_gt hKbb), Real.log_pow]
    push_cast; linarith
  have hsq_le : binEnt (Kcub a a) * binEnt (Kcub b b) ≤ (binEnt (Kcub a b)) ^ 2 := by
    have := Real.exp_le_exp.mpr hlog_sq
    rwa [Real.exp_log (mul_pos hKaa hKbb), Real.exp_log (sq_pos_of_pos hKab)] at this
  exact Real.sqrt_le_iff.mpr ⟨le_of_lt hKab, hsq_le⟩

end LogSupermod

/- ### Section 3: Mixed Entropy Inequality (Inequality #2) -/

section MixedIneq

lemma gFun_eq {a : ℝ} (ha : 0 < a) :
    gFun a = a - (Real.exp a - 1) * Real.log (1 - Real.exp (-a)) := by
  have he0 : 0 < Real.exp (-a) := Real.exp_pos (-a)
  have he1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  unfold gFun
  rw [binEnt_eq_of_Ioo he0 he1, Real.log_exp]
  have hmul : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (a + Real.log (1 - Real.exp (-a))) * hmul

lemma gFun_pos {a : ℝ} (ha : 0 < a) : 0 < gFun a := by
  unfold gFun
  exact mul_pos (Real.exp_pos a) (binEnt_pos (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith)))

lemma gFun_bounds {a : ℝ} (ha : 0 < a) :
    a + (1 - Real.exp (-a)) ≤ gFun a ∧ gFun a ≤ a + 1 := by
  rw [gFun_eq ha]
  have he0 : 0 < Real.exp (-a) := Real.exp_pos (-a)
  have he1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1e : 0 < 1 - Real.exp (-a) := by linarith
  have hmul : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlo : Real.exp (-a) ≤ -Real.log (1 - Real.exp (-a)) := by
    have := Real.log_le_sub_one_of_pos h1e; linarith
  have hhi : -Real.log (1 - Real.exp (-a)) ≤ Real.exp (-a) / (1 - Real.exp (-a)) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1e)
    rw [Real.log_inv] at h1
    have h2 : (1 - Real.exp (-a))⁻¹ - 1 = Real.exp (-a) / (1 - Real.exp (-a)) := by
      field_simp [ne_of_gt h1e]; ring
    linarith
  have hea : 0 < Real.exp a - 1 := by linarith [Real.one_lt_exp_iff.mpr ha]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hlo (le_of_lt hea)
    have h2 : (Real.exp a - 1) * Real.exp (-a) = 1 - Real.exp (-a) := by linear_combination hmul
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hhi (le_of_lt hea)
    have h2 : (Real.exp a - 1) * (Real.exp (-a) / (1 - Real.exp (-a))) = 1 := by
      field_simp [ne_of_gt h1e]; linear_combination hmul
    linarith

lemma hasDerivAt_gFun {a : ℝ} (ha : 0 < a) :
    HasDerivAt gFun (-Real.exp a * Real.log (1 - Real.exp (-a))) a := by
  have he0 : 0 < Real.exp (-a) := Real.exp_pos (-a)
  have he1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1e : 0 < 1 - Real.exp (-a) := by linarith
  have h1 : HasDerivAt (fun x => x - (Real.exp x - 1) * Real.log (1 - Real.exp (-x)))
      (1 - (Real.exp a * Real.log (1 - Real.exp (-a)) +
        (Real.exp a - 1) * (Real.exp (-a) / (1 - Real.exp (-a))))) a := by
    have ha1 : HasDerivAt (fun x : ℝ => x) 1 a := hasDerivAt_id a
    have ha2 : HasDerivAt (fun x : ℝ => Real.exp x - 1) (Real.exp a) a := by
      simpa using (Real.hasDerivAt_exp a).sub_const (1 : ℝ)
    have ha3 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-a)) a := by
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-a) * (-1)) a :=
        (Real.hasDerivAt_exp (-a)).comp a (hasDerivAt_id a).neg
      simpa using hexp.const_sub (1 : ℝ)
    have ha4 : HasDerivAt (fun x : ℝ => Real.log (1 - Real.exp (-x)))
        (Real.exp (-a) / (1 - Real.exp (-a))) a :=
      ha3.log (ne_of_gt h1e)
    exact ha1.sub (ha2.mul ha4)
  have hval : 1 - (Real.exp a * Real.log (1 - Real.exp (-a)) +
        (Real.exp a - 1) * (Real.exp (-a) / (1 - Real.exp (-a)))) =
      -Real.exp a * Real.log (1 - Real.exp (-a)) := by
    have hmul : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hterm : (Real.exp a - 1) * (Real.exp (-a) / (1 - Real.exp (-a))) = 1 := by
      rw [mul_div_assoc', sub_mul, hmul, one_mul, div_self (ne_of_gt h1e)]
    linarith only [hterm]
  rw [hval] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ha] with x hx
  exact gFun_eq hx

lemma gFun_deriv_pos {a : ℝ} (ha : 0 < a) :
    0 < -Real.exp a * Real.log (1 - Real.exp (-a)) := by
  have he1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlog : Real.log (1 - Real.exp (-a)) < 0 :=
    Real.log_neg (by linarith) (by linarith [Real.exp_pos (-a)])
  have hexp : 0 < Real.exp a := Real.exp_pos a
  nlinarith

lemma gFun_deriv_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    -Real.exp b * Real.log (1 - Real.exp (-b)) ≤ -Real.exp a * Real.log (1 - Real.exp (-a)) := by
  by_cases heq : a = b
  · rw [heq]
  have hlt : a < b := lt_of_le_of_ne hab heq
  let gp : ℝ → ℝ := fun x => -Real.exp x * Real.log (1 - Real.exp (-x))
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt gp (-Real.exp x * Real.log (1 - Real.exp (-x)) - 1 / (1 - Real.exp (-x))) x :=
    fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
      have h1e : 0 < 1 - Real.exp (-x) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx0)]
      have h1 : HasDerivAt (fun y => -Real.exp y) (-Real.exp x) x := (Real.hasDerivAt_exp x).neg
      have h2 : HasDerivAt (fun y => 1 - Real.exp (-y)) (Real.exp (-x)) x := by
        simpa using ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).const_sub (1 : ℝ)
      have h3 : HasDerivAt (fun y => Real.log (1 - Real.exp (-y)))
          (Real.exp (-x) / (1 - Real.exp (-x))) x :=
        h2.log (ne_of_gt h1e)
      have hprod := h1.mul h3
      have hval : -Real.exp x * Real.log (1 - Real.exp (-x)) +
          -Real.exp x * (Real.exp (-x) / (1 - Real.exp (-x))) =
          -Real.exp x * Real.log (1 - Real.exp (-x)) - 1 / (1 - Real.exp (-x)) := by
        have hmul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hterm : Real.exp x * (Real.exp (-x) / (1 - Real.exp (-x))) = 1 / (1 - Real.exp (-x)) := by
          rw [mul_div_assoc', hmul]
        linarith only [hterm]
      rwa [hval] at hprod
  have hcont : ContinuousOn gp (Set.Icc a b) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope gp _ hlt hcont
    (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hc0 : 0 < c := lt_trans ha hc.1
  have h1e : 0 < 1 - Real.exp (-c) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc0)]
  have hmul : Real.exp c * Real.exp (-c) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlog : -Real.log (1 - Real.exp (-c)) ≤ Real.exp (-c) / (1 - Real.exp (-c)) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1e)
    rw [Real.log_inv] at h1
    have h2 : (1 - Real.exp (-c))⁻¹ - 1 = Real.exp (-c) / (1 - Real.exp (-c)) := by
      field_simp [ne_of_gt h1e]; ring
    linarith
  have hd_le : -Real.exp c * Real.log (1 - Real.exp (-c)) - 1 / (1 - Real.exp (-c)) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hlog (le_of_lt (Real.exp_pos c))
    have h2 : Real.exp c * (Real.exp (-c) / (1 - Real.exp (-c))) = 1 / (1 - Real.exp (-c)) := by
      field_simp [ne_of_gt h1e]; exact hmul
    linarith
  rw [hslope] at hd_le
  have := mul_nonpos_of_nonpos_of_nonneg hd_le (le_of_lt (sub_pos.mpr hlt))
  rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt))] at this
  dsimp [gp] at this
  linarith

lemma gFun_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : gFun a ≤ gFun b := by
  by_cases heq : a = b
  · rw [heq]
  have hlt : a < b := lt_of_le_of_ne hab heq
  have hcont : ContinuousOn gFun (Set.Icc a b) := fun x hx =>
    (hasDerivAt_gFun (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope gFun _ hlt hcont
    (fun x hx => hasDerivAt_gFun (lt_trans ha hx.1))
  have hpos := gFun_deriv_pos (lt_trans ha hc.1)
  rw [hslope] at hpos
  have := mul_nonneg (le_of_lt hpos) (le_of_lt (sub_pos.mpr hlt))
  rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt))] at this
  linarith

lemma gFun_le_tangent {a am : ℝ} (ha : 0 < a) (ham : 0 < am) :
    gFun a ≤ gFun am + (-Real.exp am * Real.log (1 - Real.exp (-am))) * (a - am) := by
  rcases lt_trichotomy a am with hlt | rfl | hgt
  · have hcont : ContinuousOn gFun (Set.Icc a am) := fun x hx =>
      (hasDerivAt_gFun (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope gFun _ hlt hcont
      (fun x hx => hasDerivAt_gFun (lt_trans ha hx.1))
    have hanti := gFun_deriv_anti (lt_trans ha hc.1) (le_of_lt hc.2)
    rw [hslope] at hanti
    have hpos : 0 < am - a := sub_pos.mpr hlt
    have := mul_le_mul_of_nonneg_right hanti (le_of_lt hpos)
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
    linarith
  · simp
  · have hcont : ContinuousOn gFun (Set.Icc am a) := fun x hx =>
      (hasDerivAt_gFun (lt_of_lt_of_le ham hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope gFun _ hgt hcont
      (fun x hx => hasDerivAt_gFun (lt_trans ham hx.1))
    have hanti := gFun_deriv_anti ham (le_of_lt hc.1)
    rw [hslope] at hanti
    have hpos : 0 < a - am := sub_pos.mpr hgt
    have := mul_le_mul_of_nonneg_right hanti (le_of_lt hpos)
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
    linarith

lemma gFun_chord {a0 a1 t : ℝ} (ha0 : 0 < a0) (ha01 : a0 ≤ a1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * gFun a0 + t * gFun a1 ≤ gFun ((1 - t) * a0 + t * a1) := by
  let am := (1 - t) * a0 + t * a1
  have ham : 0 < am := by dsimp [am]; nlinarith
  have h0 := gFun_le_tangent ha0 ham
  have h1 := gFun_le_tangent (lt_of_lt_of_le ha0 ha01) ham
  have hcomb : (1 - t) * (a0 - am) + t * (a1 - am) = 0 := by dsimp [am]; ring
  have hmul : (1 - t) * gFun a0 + t * gFun a1 ≤
      (1 - t) * (gFun am + (-Real.exp am * Real.log (1 - Real.exp (-am))) * (a0 - am)) +
      t * (gFun am + (-Real.exp am * Real.log (1 - Real.exp (-am))) * (a1 - am)) :=
    add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith)) (mul_le_mul_of_nonneg_left h1 ht0)
  have hsimp : (1 - t) * (gFun am + (-Real.exp am * Real.log (1 - Real.exp (-am))) * (a0 - am)) +
      t * (gFun am + (-Real.exp am * Real.log (1 - Real.exp (-am))) * (a1 - am)) = gFun am := by
    linear_combination (-Real.exp am * Real.log (1 - Real.exp (-am))) * hcomb
  linarith

lemma sqrt_gFun_chord {a0 a1 t : ℝ} (ha0 : 0 < a0) (ha01 : a0 ≤ a1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.sqrt (gFun a0) + t * Real.sqrt (gFun a1) ≤
      Real.sqrt (gFun ((1 - t) * a0 + t * a1)) := by
  have hg0 : 0 ≤ gFun a0 := le_of_lt (gFun_pos ha0)
  have hg1 : 0 ≤ gFun a1 := le_of_lt (gFun_pos (lt_of_lt_of_le ha0 ha01))
  have hsq : ((1 - t) * Real.sqrt (gFun a0) + t * Real.sqrt (gFun a1)) ^ 2 ≤
      (1 - t) * gFun a0 + t * gFun a1 := by
    have h0' : (Real.sqrt (gFun a0)) ^ 2 = gFun a0 := Real.sq_sqrt hg0
    have h1' : (Real.sqrt (gFun a1)) ^ 2 = gFun a1 := Real.sq_sqrt hg1
    have hdiff : ((1 - t) * gFun a0 + t * gFun a1) -
        ((1 - t) * Real.sqrt (gFun a0) + t * Real.sqrt (gFun a1)) ^ 2 =
        t * (1 - t) * (Real.sqrt (gFun a0) - Real.sqrt (gFun a1)) ^ 2 := by
      have hring : ((1 - t) * (Real.sqrt (gFun a0)) ^ 2 + t * (Real.sqrt (gFun a1)) ^ 2) -
          ((1 - t) * Real.sqrt (gFun a0) + t * Real.sqrt (gFun a1)) ^ 2 =
          t * (1 - t) * (Real.sqrt (gFun a0) - Real.sqrt (gFun a1)) ^ 2 := by ring
      rwa [h0', h1'] at hring
    have hnn : 0 ≤ t * (1 - t) * (Real.sqrt (gFun a0) - Real.sqrt (gFun a1)) ^ 2 := by
      exact mul_nonneg (mul_nonneg ht0 (by linarith)) (sq_nonneg _)
    linarith
  exact Real.le_sqrt_of_sq_le (le_trans hsq (gFun_chord ha0 ha01 ht0 ht1))

/- #### Lemma B2: $h(K(u, u)) \ge \frac{8}{5} u h(u)$ on $(0, 1)$ -/

def b2HiOpt (u0p u0q u1p u1q : ℕ) : Option (ℕ × ℕ) :=
  if 2 * u0p ≤ u0q && u1q ≤ 2 * u1p then hNat 1 2
  else match hNat u0p u0q, hNat u1p u1q with
    | some (_, a), some (_, b) => some (0, max a b)
    | _, _ => none

def b2Ok (u0p u0q u1p u1q : ℕ) : Bool :=
  match hKdiagLoNat u0p u0q, hKdiagLoNat u1p u1q, b2HiOpt u0p u0q u1p u1q with
  | some ka, some kb, some (_, hhi) =>
    decide (5 * u1q * min ka kb > 8 * u1p * hhi)
  | _, _, _ => false

def checkB2 (t : Tree1D) (u0p u0q u1p u1q : ℕ) : Bool :=
  match t with
  | .leaf => b2Ok u0p u0q u1p u1q
  | .split mp mq lo hi =>
    decide (0 < mq ∧ u0p * mq < mp * u0q ∧ mp * u1q < u1p * mq) &&
      checkB2 lo u0p u0q mp mq && checkB2 hi mp mq u1p u1q

def b2Cert : Tree1D := (.split 36 115 (.split 23 130 (.split 9 65 (.split 18 151 (.split 8 73 (.split 11 105 .leaf .leaf) (.split 19 166 .leaf .leaf)) (.split 21 163 (.split 16 129 .leaf .leaf) (.split 25 187 .leaf .leaf))) (.split 29 184 (.split 29 196 (.split 1 7 .leaf .leaf) (.split 11 72 .leaf .leaf)) (.split 33 197 (.split 20 123 .leaf .leaf) (.split 31 180 .leaf .leaf)))) (.split 49 200 (.split 27 128 (.split 32 165 (.split 28 151 (.split 25 138 .leaf .leaf) (.split 11 58 .leaf .leaf)) (.split 33 163 .leaf .leaf)) (.split 44 193 (.split 9 41 .leaf .leaf) (.split 35 148 .leaf .leaf))) (.split 12 43 (.split 49 187 (.split 18 71 .leaf .leaf) (.split 23 85 .leaf .leaf)) (.split 45 152 (.split 44 153 .leaf .leaf) (.split 60 197 .leaf .leaf))))) (.split 36 65 (.split 75 173 (.split 53 142 (.split 35 102 (.split 21 64 (.split 42 131 .leaf .leaf) (.split 49 146 .leaf .leaf)) (.split 24 67 .leaf .leaf)) (.split 48 119 (.split 73 188 .leaf .leaf) (.split 59 141 .leaf .leaf))) (.split 39 79 (.split 70 151 (.split 61 136 .leaf .leaf) (.split 56 117 .leaf .leaf)) (.split 11 21 (.split 29 57 .leaf .leaf) (.split 104 193 .leaf .leaf)))) (.split 102 133 (.split 35 53 (.split 17 28 (.split 101 174 (.split 38 67 .leaf .leaf) (.split 19 32 .leaf .leaf)) (.split 109 172 (.split 85 137 .leaf .leaf) (.split 11 17 .leaf .leaf))) (.split 142 199 (.split 79 115 (.split 64 95 (.split 2 3 .leaf .leaf) (.split 83 122 .leaf .leaf)) (.split 138 197 (.split 111 160 .leaf .leaf) (.split 111 157 .leaf .leaf))) (.split 57 77 (.split 141 194 (.split 139 193 (.split 119 166 .leaf .leaf) (.split 123 170 .leaf .leaf)) (.split 146 199 (.split 111 152 .leaf .leaf) (.split 14 19 .leaf .leaf))) (.split 52 69 (.split 121 162 (.split 29 39 .leaf .leaf) (.split 3 4 .leaf (.split 103 137 .leaf .leaf))) (.split 111 146 (.split 109 144 (.split 71 94 .leaf .leaf) (.split 22 29 .leaf .leaf)) (.split 42 55 (.split 16 21 .leaf .leaf) (.split 75 98 .leaf .leaf))))))) (.split 145 166 (.split 73 89 (.split 123 155 (.split 71 91 (.split 41 53 (.split 57 74 (.split 93 121 .leaf .leaf) (.split 44 57 .leaf .leaf)) (.split 101 130 (.split 69 89 .leaf .leaf) (.split 109 140 .leaf .leaf))) (.split 48 61 (.split 105 134 (.split 147 188 .leaf .leaf) (.split 117 149 .leaf .leaf)) (.split 113 143 (.split 138 175 .leaf .leaf) (.split 156 197 .leaf .leaf)))) (.split 117 145 (.split 4 5 (.split 149 187 (.split 66 83 .leaf .leaf) (.split 99 124 .leaf .leaf)) (.split 139 173 (.split 93 116 (.split 157 196 .leaf .leaf) (.split 61 76 .leaf .leaf)) (.split 62 77 (.split 37 46 .leaf .leaf) (.split 133 165 .leaf .leaf)))) (.split 48 59 (.split 111 137 (.split 38 47 (.split 21 26 .leaf .leaf) (.split 157 194 .leaf .leaf)) (.split 82 101 (.split 103 127 .leaf .leaf) (.split 152 187 .leaf .leaf))) (.split 58 71 (.split 75 92 (.split 136 167 .leaf .leaf) (.split 71 87 .leaf .leaf)) (.split 158 193 (.split 157 192 .leaf .leaf) (.split 59 72 .leaf .leaf)))))) (.split 94 111 (.split 5 6 (.split 105 127 (.split 14 17 (.split 143 174 (.split 78 95 .leaf .leaf) (.split 116 141 .leaf .leaf)) (.split 151 183 (.split 61 74 .leaf .leaf) (.split 147 178 .leaf .leaf))) (.split 127 153 (.split 140 169 (.split 24 29 .leaf .leaf) (.split 34 41 .leaf .leaf)) (.split 84 101 (.split 113 136 .leaf .leaf) (.split 164 197 .leaf .leaf)))) (.split 21 25 (.split 128 153 (.split 86 103 (.split 166 199 .leaf .leaf) (.split 56 67 .leaf .leaf)) (.split 140 167 (.split 67 80 .leaf .leaf) (.split 120 143 .leaf .leaf))) (.split 167 198 (.split 117 139 (.split 37 44 .leaf .leaf) (.split 91 108 .leaf .leaf)) (.split 131 155 (.split 141 167 .leaf .leaf) .leaf)))) (.split 123 143 (.split 134 157 (.split 159 187 (.split 28 33 .leaf (.split 141 166 .leaf .leaf)) (.split 23 27 .leaf .leaf)) (.split 6 7 (.split 136 159 (.split 135 158 .leaf .leaf) .leaf) (.split 164 191 .leaf .leaf))) (.split 13 15 (.split 158 183 (.split 106 123 .leaf .leaf) (.split 141 163 .leaf .leaf)) (.split 154 177 (.split 33 38 .leaf .leaf) (.split 34 39 .leaf .leaf)))))) (.split 177 191 (.split 9 10 (.split 47 53 (.split 169 192 (.split 121 138 (.split 7 8 .leaf .leaf) (.split 94 107 .leaf .leaf)) (.split 91 103 (.split 97 110 .leaf .leaf) (.split 131 148 .leaf .leaf))) (.split 176 197 (.split 81 91 (.split 175 197 .leaf .leaf) (.split 173 194 .leaf .leaf)) (.split 165 184 (.split 145 162 .leaf .leaf) (.split 168 187 .leaf .leaf)))) (.split 137 150 (.split 68 75 (.split 159 176 (.split 156 173 .leaf .leaf) (.split 162 179 .leaf .leaf)) (.split 91 100 (.split 109 120 .leaf .leaf) (.split 165 181 .leaf .leaf))) (.split 23 25 (.split 11 12 (.split 183 200 .leaf .leaf) (.split 45 49 .leaf .leaf)) (.split 181 196 (.split 106 115 .leaf .leaf) (.split 173 187 .leaf .leaf))))) (.split 184 193 (.split 47 50 (.split 14 15 (.split 93 100 (.split 181 195 .leaf .leaf) (.split 150 161 .leaf .leaf)) (.split 74 79 (.split 187 200 .leaf .leaf) (.split 137 146 .leaf .leaf))) (.split 71 75 (.split 183 194 (.split 113 120 .leaf .leaf) (.split 189 200 .leaf .leaf)) (.split 19 20 (.split 147 155 .leaf .leaf) (.split 138 145 .leaf .leaf)))) (.split 29 30 (.split 24 25 (.split 177 185 (.split 85 89 .leaf .leaf) (.split 23 24 .leaf .leaf)) (.split 184 191 (.split 176 183 .leaf .leaf) (.split 193 200 .leaf .leaf))) (.split 73 75 (.split 97 100 (.split 153 158 .leaf .leaf) (.split 103 106 .leaf .leaf)) (.split 167 171 (.split 39 40 .leaf .leaf) (.split 45 46 .leaf .leaf))))))))))

private theorem b2Cert_ok : checkB2 b2Cert 1 10 98 100 = true := by decide

lemma b2Ok_sound {u0p u0q u1p u1q : ℕ}
    (hu0p : 0 < u0p) (hu01 : u0p * u1q < u1p * u0q) (hu1q : u1p < u1q)
    (hok : b2Ok u0p u0q u1p u1q = true) :
    ∀ u : ℝ, (u0p : ℝ) / (u0q : ℝ) ≤ u → u ≤ (u1p : ℝ) / (u1q : ℝ) →
      (8 / 5) * u * binEnt u ≤ binEnt (Kcub u u) := by
  have hu1p : 0 < u1p := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hu01
  have hu0q : 0 < u0q := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hu01
  have hu0_lt : u0p < u0q := by nlinarith
  unfold b2Ok at hok
  cases hka : hKdiagLoNat u0p u0q with
  | none => rw [hka] at hok; simp at hok
  | some ka =>
    cases hkb : hKdiagLoNat u1p u1q with
    | none => rw [hka, hkb] at hok; simp at hok
    | some kb =>
      rw [hka, hkb] at hok
      cases hh : b2HiOpt u0p u0q u1p u1q with
      | none => rw [hh] at hok; simp at hok
      | some vh =>
        rcases vh with ⟨_, hhi⟩
        rw [hh] at hok; dsimp only at hok
        have hineq : 8 * u1p * hhi < 5 * u1q * min ka kb := of_decide_eq_true hok
        intro u hu0 hu1
        have hu0qR : (0 : ℝ) < (u0q : ℝ) := Nat.cast_pos.mpr hu0q
        have hu1qR : (0 : ℝ) < (u1q : ℝ) := Nat.cast_pos.mpr (lt_trans hu1p hu1q)
        have hu0_pos : (0 : ℝ) < (u0p : ℝ) / (u0q : ℝ) := div_pos (Nat.cast_pos.mpr hu0p) hu0qR
        have hu1_lt1 : (u1p : ℝ) / (u1q : ℝ) < 1 := (div_lt_one hu1qR).mpr (Nat.cast_lt.mpr hu1q)
        have hu_pos : 0 < u := lt_of_lt_of_le hu0_pos hu0
        have hu_lt1 : u < 1 := lt_of_le_of_lt hu1 hu1_lt1
        have hka_s := hKdiagLoNat_sound hu0p hu0_lt hka
        have hkb_s := hKdiagLoNat_sound hu1p hu1q hkb
        have hK_lo : ((min ka kb : ℕ) : ℝ) / (S : ℝ) ≤ binEnt (Kcub u u) := by
          have h1 : ((min ka kb : ℕ) : ℝ) / (S : ℝ) ≤
              min (binEnt (Kcub ((u0p : ℝ) / (u0q : ℝ)) ((u0p : ℝ) / (u0q : ℝ))))
                  (binEnt (Kcub ((u1p : ℝ) / (u1q : ℝ)) ((u1p : ℝ) / (u1q : ℝ)))) :=
            le_min
              (le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.min_le_left ka kb)) (le_of_lt S_pos)) hka_s)
              (le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.min_le_right ka kb)) (le_of_lt S_pos)) hkb_s)
          have h2 := binEnt_min_le
            (Kcub_pos hu0_pos (le_of_lt (lt_of_le_of_lt (le_trans hu0 hu1) hu1_lt1))
              hu0_pos (le_of_lt (lt_of_le_of_lt (le_trans hu0 hu1) hu1_lt1)))
            (Kcub_diag_mono (le_of_lt hu0_pos) hu0 (le_of_lt hu_lt1))
            (Kcub_diag_mono (le_of_lt hu_pos) hu1 (le_of_lt hu1_lt1))
            (Kcub_lt_one (lt_of_lt_of_le hu_pos hu1) hu1_lt1 (lt_of_lt_of_le hu_pos hu1) hu1_lt1)
          exact le_trans h1 h2
        have hbin_hi : binEnt u ≤ (hhi : ℝ) / (S : ℝ) := by
          unfold b2HiOpt at hh
          by_cases hstr : (2 * u0p ≤ u0q && u1q ≤ 2 * u1p) = true
          · rw [if_pos hstr] at hh
            obtain ⟨_, hb⟩ := hNat_sound (p := 1) (q := 2) (by omega) (by omega) hh
            have h12 : ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
            rw [h12] at hb
            exact le_trans (binEnt_le_half hu_pos hu_lt1) hb
          · rw [if_neg hstr] at hh
            cases ha' : hNat u0p u0q with
            | none => rw [ha'] at hh; cases hh
            | some va =>
              rcases va with ⟨_, a⟩
              cases hb' : hNat u1p u1q with
              | none => rw [ha', hb'] at hh; cases hh
              | some vb =>
                rcases vb with ⟨_, b⟩
                rw [ha', hb'] at hh
                injection hh with hp
                have hhhi : hhi = max a b := (Prod.mk.inj hp).2.symm
                rw [hhhi]
                obtain ⟨_, ha_s⟩ := hNat_sound hu0p hu0_lt ha'
                obtain ⟨_, hb_s⟩ := hNat_sound hu1p hu1q hb'
                have hns : (u1p : ℝ) / (u1q : ℝ) ≤ 1 / 2 ∨ 1 / 2 ≤ (u0p : ℝ) / (u0q : ℝ) := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_le] at hstr
                  rcases hstr with h1 | h2
                  · right
                    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hu0qR]
                    have : (u0q : ℝ) < 2 * (u0p : ℝ) := by exact_mod_cast h1
                    linarith
                  · left
                    rw [div_le_div_iff₀ hu1qR (by norm_num : (0 : ℝ) < 2)]
                    have : 2 * (u1p : ℝ) < (u1q : ℝ) := by exact_mod_cast h2
                    linarith
                exact le_trans (binEnt_le_max_of_not_straddle hu0_pos hu0 hu1 hu1_lt1 hns)
                  (max_le
                    (le_trans ha_s (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_max_left a b)) (le_of_lt S_pos)))
                    (le_trans hb_s (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_max_right a b)) (le_of_lt S_pos))))
        have hineqR : 8 * (u1p : ℝ) * (hhi : ℝ) ≤ 5 * (u1q : ℝ) * ((min ka kb : ℕ) : ℝ) := by
          exact_mod_cast (le_of_lt hineq)
        have hstep : (8 / 5) * ((u1p : ℝ) / (u1q : ℝ)) * ((hhi : ℝ) / (S : ℝ)) ≤
            ((min ka kb : ℕ) : ℝ) / (S : ℝ) := by
          have hden : (0 : ℝ) < 5 * (u1q : ℝ) * (S : ℝ) := mul_pos (mul_pos (by norm_num) hu1qR) S_pos
          rw [← mul_le_mul_iff_left₀ hden]
          have hl : 5 * (u1q : ℝ) * (S : ℝ) * ((8 / 5) * ((u1p : ℝ) / (u1q : ℝ)) * ((hhi : ℝ) / (S : ℝ))) =
              8 * (u1p : ℝ) * (hhi : ℝ) := by field_simp [ne_of_gt hu1qR, ne_of_gt S_pos]
          have hr : 5 * (u1q : ℝ) * (S : ℝ) * (((min ka kb : ℕ) : ℝ) / (S : ℝ)) =
              5 * (u1q : ℝ) * ((min ka kb : ℕ) : ℝ) := by field_simp [ne_of_gt S_pos]
          linarith
        have hmul : (8 / 5) * u * binEnt u ≤ (8 / 5) * ((u1p : ℝ) / (u1q : ℝ)) * ((hhi : ℝ) / (S : ℝ)) :=
          mul_le_mul (by linarith) hbin_hi (binEnt_nonneg (le_of_lt hu_pos) (le_of_lt hu_lt1)) (by positivity)
        linarith

lemma checkB2_sound : ∀ t u0p u0q u1p u1q,
    0 < u0p → u0p * u1q < u1p * u0q → u1p < u1q →
    checkB2 t u0p u0q u1p u1q = true →
    ∀ u : ℝ, (u0p : ℝ) / (u0q : ℝ) ≤ u → u ≤ (u1p : ℝ) / (u1q : ℝ) →
      (8 / 5) * u * binEnt u ≤ binEnt (Kcub u u) := by
  intro t
  induction t with
  | leaf =>
    intro u0p u0q u1p u1q h1 h2 h3 hok
    exact b2Ok_sound h1 h2 h3 hok
  | split mp mq lo hi ihLo ihHi =>
    intro u0p u0q u1p u1q h1 h2 h3 hok u hu0 hu1
    simp only [checkB2, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hmq, hlt1, hlt2⟩, hlo⟩, hhi⟩ := hok
    have hmp : 0 < mp := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hlt1
    have hmp_lt : mp < mq := by
      have hu1q : 0 < u1q := by omega
      nlinarith
    by_cases hum : u ≤ (mp : ℝ) / (mq : ℝ)
    · exact ihLo u0p u0q mp mq h1 hlt1 hmp_lt hlo u hu0 hum
    · exact ihHi mp mq u1p u1q hmp hlt2 h3 hhi u (le_of_not_ge hum) hu1

lemma b2_ineq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (8 / 5) * u * binEnt u ≤ binEnt (Kcub u u) := by
  by_cases hlo : u ≤ 1 / 10
  · -- Analytic on (0, 1/10]: Kcub u u ≥ u^2, both ≤ 1/2
    have hK_ge : u ^ 2 ≤ Kcub u u := by
      unfold Kcub; nlinarith [fCub_nonneg (le_of_lt hu0) (le_of_lt hu1)]
    have hK_le : Kcub u u ≤ 1 / 2 := by
      have hu2 : u ^ 2 ≤ 1 / 100 := by nlinarith only [hu0, hlo]
      have hfu : fCub u ≤ 1 / 100 := by unfold fCub; nlinarith only [hu0, hu1, hu2]
      have hfu0 : 0 ≤ fCub u := fCub_nonneg (le_of_lt hu0) (le_of_lt hu1)
      unfold Kcub; nlinarith only [hu2, hfu, hfu0]
    have hmono : binEnt (u ^ 2) ≤ binEnt (Kcub u u) :=
      binEnt_mono_left (sq_pos_of_pos hu0) hK_ge hK_le
    have hlog_u : -Real.log u ≥ 23 / 10 := by
      have h10 : (10 : ℝ) ≤ 1 / u := by rw [le_div_iff₀ hu0]; linarith
      have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 10) h10
      have hnat : logPosNat 10 1 = some (230258480, 230258660) := by decide
      have hbound := (logPosNat_sound (p := 10) (q := 1) (by omega) (by omega) hnat).1
      rw [Nat.cast_ofNat, Nat.cast_one, div_one] at hbound
      have hSval : (S : ℝ) = 100000000 := by unfold S; norm_num
      rw [hSval] at hbound
      rw [Real.log_div one_ne_zero (ne_of_gt hu0), Real.log_one, zero_sub] at hl
      linarith
    have hu2_lo : binEnt (u ^ 2) ≥ u ^ 2 * (-2 * Real.log u + 1 - u ^ 2) := by
      rw [binEnt_eq_of_Ioo (sq_pos_of_pos hu0) (by nlinarith), Real.log_pow]
      push_cast
      have h1 : Real.log (1 - u ^ 2) ≤ -u ^ 2 := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 - u ^ 2 by nlinarith); linarith
      nlinarith
    have hu_hi : binEnt u ≤ u * (-Real.log u + 1) := by
      rw [binEnt_eq_of_Ioo hu0 hu1]
      have h1 : -Real.log (1 - u) ≤ u / (1 - u) := by
        have ha := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 - u by linarith))
        rw [Real.log_inv] at ha
        have hb : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [show 1 - u ≠ 0 by linarith]; ring
        linarith
      have h2 : (1 - u) * (-Real.log (1 - u)) ≤ u := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - u by linarith)
        rwa [mul_div_cancel₀ _ (show 1 - u ≠ 0 by linarith)] at this
      linarith
    have hcore : (8 / 5) * u * (u * (-Real.log u + 1)) ≤ u ^ 2 * (-2 * Real.log u + 1 - u ^ 2) := by
      have : u ^ 2 * (-2 * Real.log u + 1 - u ^ 2) - (8 / 5) * u * (u * (-Real.log u + 1)) =
          u ^ 2 * ((2 / 5) * (-Real.log u) - 3 / 5 - u ^ 2) := by ring
      have hpos : 0 ≤ (2 / 5) * (-Real.log u) - 3 / 5 - u ^ 2 := by nlinarith
      nlinarith [sq_nonneg u]
    nlinarith
  · push Not at hlo
    by_cases hhi : u ≤ 98 / 100
    · exact checkB2_sound b2Cert 1 10 98 100 (by omega) (by omega) (by omega) b2Cert_ok
        u (by norm_num; linarith) (by norm_num; linarith)
    · push Not at hhi
      -- Analytic on (98/100, 1): x = 1 - u ∈ (0, 1/50), z = 1 - K(u, u) ∈ [49/25 x, 2 x]
      let x := 1 - u
      have hx0 : 0 < x := by dsimp [x]; linarith
      have hx50 : x < 1 / 50 := by dsimp [x]; linarith
      let z := 1 - Kcub u u
      have hz_hi : z ≤ 2 * x := by
        dsimp [z, x]; unfold Kcub fCub
        have hid : 2 * (1 - u) - (1 - (u * u + u ^ 2 * (1 - u) * (u ^ 2 * (1 - u)))) =
            (1 - u) ^ 2 * (1 + u ^ 4) := by ring
        have hnn : 0 ≤ (1 - u) ^ 2 * (1 + u ^ 4) := by positivity
        linarith only [hid, hnn]
      have hz_lo : (49 / 25) * x ≤ z := by
        dsimp [z, x]; unfold Kcub fCub
        have hu4 : u ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hu0) (le_of_lt hu1)
        have h1 : 1 - (u * u + u ^ 2 * (1 - u) * (u ^ 2 * (1 - u))) =
            (1 - u) * (2 - (1 - u) * (1 + u ^ 4)) := by ring
        have h2 : (1 - u) * (1 + u ^ 4) ≤ (1 / 50) * 2 := by nlinarith only [hu0, hu1, hhi, hu4]
        nlinarith only [h1, h2, hu1]
      have hz0 : 0 < z := by linarith
      have hz1 : z < 1 := by linarith
      have hKz : binEnt (Kcub u u) = binEnt z := by
        rw [← binEnt_symm]
      have hK_lo : z * (1 - Real.log z - z) ≤ binEnt z := by
        rw [binEnt_eq_of_Ioo hz0 hz1]
        have h1 : Real.log (1 - z) ≤ -z := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 - z by linarith); linarith
        nlinarith
      have hx_hi : binEnt u ≤ x * (1 - Real.log x) := by
        rw [← binEnt_symm, binEnt_eq_of_Ioo hx0 (by linarith)]
        have h1 : -Real.log (1 - x) ≤ x / (1 - x) := by
          have ha := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 - x by linarith))
          rw [Real.log_inv] at ha
          have hb : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [show 1 - x ≠ 0 by linarith]; ring
          linarith
        have h2 : (1 - x) * (-Real.log (1 - x)) ≤ x := by
          have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - x by linarith)
          rwa [mul_div_cancel₀ _ (show 1 - x ≠ 0 by linarith)] at this
        linarith
      have hlog_x : 39 / 10 ≤ -Real.log x := by
        have h50 : (50 : ℝ) ≤ 1 / x := by rw [le_div_iff₀ hx0]; linarith
        have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 50) h50
        have hnat : logPosNat 50 1 = some (391202230, 391202573) := by decide
        have hbound := (logPosNat_sound (p := 50) (q := 1) (by omega) (by omega) hnat).1
        rw [Nat.cast_ofNat, Nat.cast_one, div_one] at hbound
        have hSval : (S : ℝ) = 100000000 := by unfold S; norm_num
        rw [hSval] at hbound
        rw [Real.log_div one_ne_zero (ne_of_gt hx0), Real.log_one, zero_sub] at hl
        linarith
      have hln2 : Real.log 2 ≤ 7 / 10 := by
        have h := ln2_bounds.2
        have hSval : (S : ℝ) = 100000000 := by unfold S; norm_num
        have hLval : (LN2_HI : ℝ) = 69314763 := by unfold LN2_HI; norm_num
        rw [hSval, hLval] at h; linarith
      have hlog_z : Real.log z ≤ Real.log 2 + Real.log x := by
        rw [← Real.log_mul (by norm_num) (ne_of_gt hx0)]
        exact Real.log_le_log hz0 hz_hi
      have hfactor : 1 - Real.log z - z ≥ 1 - Real.log x - 7 / 10 - 1 / 25 := by linarith
      have hK_lo2 : (49 / 25) * x * (1 - Real.log x - 7 / 10 - 1 / 25) ≤ binEnt (Kcub u u) := by
        rw [hKz]
        have h1 : (49 / 25) * x * (1 - Real.log x - 7 / 10 - 1 / 25) ≤ z * (1 - Real.log z - z) :=
          mul_le_mul hz_lo hfactor (by linarith) (le_of_lt hz0)
        linarith
      have hrhs : (8 / 5) * u * binEnt u ≤ (8 / 5) * x * (1 - Real.log x) := by
        have hu_le : u ≤ 1 := le_of_lt hu1
        have h1 : u * binEnt u ≤ 1 * (x * (1 - Real.log x)) :=
          mul_le_mul hu_le hx_hi (binEnt_nonneg (le_of_lt hu0) (le_of_lt hu1)) zero_le_one
        linarith
      nlinarith

/- #### Shared Ratio Lemma and Three Analytic Boundary Strips -/

lemma quad_ratio_small {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hratio : gFun (-Real.log v) ≤ (144 / 1000) * gFun (-Real.log u)) :
    (16201 / 20000) * (v * binEnt u + u * binEnt v) ≤
      (41 / 50) * binEnt (u * v) + (9 / 50) * Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) := by
  let a := -Real.log u
  let b := -Real.log v
  have ha : 0 < a := by dsimp [a]; linarith [Real.log_neg hu0 hu1]
  have hb : 0 < b := by dsimp [b]; linarith [Real.log_neg hv0 hv1]
  have hga : 0 < gFun a := gFun_pos ha
  have hgb : 0 < gFun b := gFun_pos hb
  have huv_g : binEnt (u * v) / (u * v) = gFun (a + b) := by
    unfold gFun; dsimp [a, b]
    rw [Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hu0, Real.exp_log hv0]
    have : -( -Real.log u + -Real.log v) = Real.log u + Real.log v := by ring
    rw [this, Real.exp_add, Real.exp_log hu0, Real.exp_log hv0]
    field_simp [ne_of_gt hu0, ne_of_gt hv0]
  have hu_g : binEnt u / u = gFun a := by
    unfold gFun; dsimp [a]
    rw [neg_neg, Real.exp_neg, Real.exp_log hu0]; field_simp [ne_of_gt hu0]
  have hv_g : binEnt v / v = gFun b := by
    unfold gFun; dsimp [b]
    rw [neg_neg, Real.exp_neg, Real.exp_log hv0]; field_simp [ne_of_gt hv0]
  have hgab : gFun a ≤ gFun (a + b) := gFun_mono ha (by linarith)
  have hb2u := b2_ineq hu0 hu1
  have hb2v := b2_ineq hv0 hv1
  have hsqrt_lo : (8 / 5) * Real.sqrt (gFun a * gFun b) ≤
      Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) / (u * v) := by
    rw [le_div_iff₀ (mul_pos hu0 hv0)]
    have hmul : ((8 / 5) * Real.sqrt (gFun a * gFun b) * (u * v)) ^ 2 ≤
        binEnt (Kcub u u) * binEnt (Kcub v v) := by
      have hsq : ((8 / 5) * Real.sqrt (gFun a * gFun b) * (u * v)) ^ 2 =
          ((8 / 5) * u * binEnt u) * ((8 / 5) * v * binEnt v) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hga) (le_of_lt hgb)), ← hu_g, ← hv_g]
        field_simp [ne_of_gt hu0, ne_of_gt hv0]
      rw [hsq]
      exact mul_le_mul hb2u hb2v
        (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hv0)) (binEnt_nonneg (le_of_lt hv0) (le_of_lt hv1)))
        (binEnt_nonneg (le_of_lt (Kcub_pos hu0 (le_of_lt hu1) hu0 (le_of_lt hu1)))
          (le_of_lt (Kcub_lt_one hu0 hu1 hu0 hu1)))
    exact Real.le_sqrt_of_sq_le hmul
  let t := Real.sqrt (gFun b / gFun a)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = gFun b / gFun a := Real.sq_sqrt (div_nonneg (le_of_lt hgb) (le_of_lt hga))
  have ht_le : t ≤ 38 / 100 := by
    have hsq : t ^ 2 ≤ (38 / 100 : ℝ) ^ 2 := by
      rw [ht_sq, div_le_iff₀ hga]; nlinarith only [hratio, hga]
    nlinarith only [hsq, ht0]
  have hquad : 0 ≤ 199 + 5760 * t - 16201 * t ^ 2 := by nlinarith only [ht0, ht_le]
  have ht_prod : t * gFun a = Real.sqrt (gFun a * gFun b) := by
    have hsq : (t * gFun a) ^ 2 = gFun a * gFun b := by
      rw [mul_pow, ht_sq]; field_simp [ne_of_gt hga]
    rw [← hsq, Real.sqrt_sq (mul_nonneg ht0 (le_of_lt hga))]
  have hscaled : (16201 / 20000) * (gFun a + gFun b) ≤
      (41 / 50) * gFun (a + b) + (9 / 50) * (Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) / (u * v)) := by
    have hgb_eq : gFun b = t ^ 2 * gFun a := by rw [ht_sq]; field_simp [ne_of_gt hga]
    have h1 : 16201 * (gFun a + gFun b) ≤ 16400 * gFun a + 5760 * Real.sqrt (gFun a * gFun b) := by
      rw [← ht_prod, hgb_eq]
      have hid : 16400 * gFun a + 5760 * (t * gFun a) - 16201 * (gFun a + t ^ 2 * gFun a) =
          gFun a * (199 + 5760 * t - 16201 * t ^ 2) := by ring
      nlinarith only [hid, hga, hquad]
    linarith only [h1, hgab, hsqrt_lo]
  have hfin := mul_le_mul_of_nonneg_right hscaled (le_of_lt (mul_pos hu0 hv0))
  have hl : (16201 / 20000) * (gFun a + gFun b) * (u * v) =
      (16201 / 20000) * (v * binEnt u + u * binEnt v) := by
    rw [← hu_g, ← hv_g]; field_simp [ne_of_gt hu0, ne_of_gt hv0]
  have hr : ((41 / 50) * gFun (a + b) +
      (9 / 50) * (Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) / (u * v))) * (u * v) =
      (41 / 50) * binEnt (u * v) + (9 / 50) * Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) := by
    rw [← huv_g]; field_simp [ne_of_gt hu0, ne_of_gt hv0]
  linarith

lemma ineq2_boundary1 {u v : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (huv : u ≤ v) (hv1 : v < 1) :
    (16201 / 20000) * (v * binEnt u + u * binEnt v) ≤
      (41 / 50) * binEnt (u * v) + (9 / 50) * Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) := by
  let a := -Real.log u
  let b := -Real.log v
  have hu1 : u < 1 := by linarith
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  have ha : 0 < a := by dsimp [a]; linarith [Real.log_neg hu0 hu1]
  have hb : 0 < b := by dsimp [b]; linarith [Real.log_neg hv0 hv1]
  have ha_ge : Real.log ((1000 : ℝ) / 1) ≤ a := by
    dsimp [a]
    have h1 : (1000 : ℝ) / 1 ≤ 1 / u := by rw [div_one, le_div_iff₀ hu0]; linarith
    have hl := Real.log_le_log (by norm_num) h1
    rw [Real.log_div one_ne_zero (ne_of_gt hu0), Real.log_one, zero_sub] at hl
    exact hl
  have hga_lo : 79 / 10 ≤ gFun a := by
    have hnat : gNat 1 1000 = some (790725000, 790744000) := by decide
    have hs := (gNat_sound (p := 1) (q := 1000) (by omega) (by omega) hnat).1
    have hSval : (S : ℝ) = 100000000 := by unfold S; norm_num
    rw [hSval] at hs
    have hmono := gFun_mono (Real.log_pos (by norm_num : (1 : ℝ) < (1000 : ℕ) / (1 : ℕ))) (by
      push_cast; exact ha_ge)
    norm_num at hs hmono ⊢
    linarith
  by_cases hgb_sm : gFun b ≤ 11 / 10
  · apply quad_ratio_small hu0 hu1 hv0 hv1
    dsimp [a, b] at hga_lo hgb_sm ⊢
    nlinarith
  · push Not at hgb_sm
    have hga : 0 < gFun a := gFun_pos ha
    have hgb : 0 < gFun b := gFun_pos hb
    have h1 : gFun a ≤ a + 1 := (gFun_bounds ha).2
    have h2 : gFun b ≤ b + 1 := (gFun_bounds hb).2
    have h3 : a + b + (1 - Real.exp (-(a + b))) ≤ gFun (a + b) := (gFun_bounds (add_pos ha hb)).1
    have hexp_ab : Real.exp (-(a + b)) = u * v := by
      dsimp [a, b]
      have : -(-Real.log u + -Real.log v) = Real.log u + Real.log v := by ring
      rw [this, Real.exp_add, Real.exp_log hu0, Real.exp_log hv0]
    have hgab_lo : gFun a + gFun b - 1001 / 1000 ≤ gFun (a + b) := by
      rw [hexp_ab] at h3
      have huv_le : u * v ≤ 1 / 1000 := by nlinarith
      linarith
    have hsqrt_g : 29 / 10 ≤ Real.sqrt (gFun a * gFun b) := by
      apply Real.le_sqrt_of_sq_le; nlinarith
    have hb2u := b2_ineq hu0 hu1
    have hb2v := b2_ineq hv0 hv1
    have hu_g : binEnt u / u = gFun a := by
      unfold gFun; dsimp [a]
      rw [neg_neg, Real.exp_neg, Real.exp_log hu0]; field_simp [ne_of_gt hu0]
    have hv_g : binEnt v / v = gFun b := by
      unfold gFun; dsimp [b]
      rw [neg_neg, Real.exp_neg, Real.exp_log hv0]; field_simp [ne_of_gt hv0]
    have huv_g : binEnt (u * v) / (u * v) = gFun (a + b) := by
      unfold gFun; dsimp [a, b]
      rw [Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hu0, Real.exp_log hv0]
      have : -(-Real.log u + -Real.log v) = Real.log u + Real.log v := by ring
      rw [this, Real.exp_add, Real.exp_log hu0, Real.exp_log hv0]
      field_simp [ne_of_gt hu0, ne_of_gt hv0]
    have hsqrt_lo : (8 / 5) * Real.sqrt (gFun a * gFun b) ≤
        Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) / (u * v) := by
      rw [le_div_iff₀ (mul_pos hu0 hv0)]
      have hmul : ((8 / 5) * Real.sqrt (gFun a * gFun b) * (u * v)) ^ 2 ≤
          binEnt (Kcub u u) * binEnt (Kcub v v) := by
        have hsq : ((8 / 5) * Real.sqrt (gFun a * gFun b) * (u * v)) ^ 2 =
            ((8 / 5) * u * binEnt u) * ((8 / 5) * v * binEnt v) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hga) (le_of_lt hgb)), ← hu_g, ← hv_g]
          field_simp [ne_of_gt hu0, ne_of_gt hv0]
        rw [hsq]
        exact mul_le_mul hb2u hb2v
          (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hv0)) (binEnt_nonneg (le_of_lt hv0) (le_of_lt hv1)))
          (binEnt_nonneg (le_of_lt (Kcub_pos hu0 (le_of_lt hu1) hu0 (le_of_lt hu1)))
            (le_of_lt (Kcub_lt_one hu0 hu1 hu0 hu1)))
      exact Real.le_sqrt_of_sq_le hmul
    have hscaled : (16201 / 20000) * (gFun a + gFun b) ≤
        (41 / 50) * gFun (a + b) + (9 / 50) * (Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) / (u * v)) := by
      linarith only [hga_lo, hgb_sm, hgab_lo, hsqrt_g, hsqrt_lo]
    have hfin := mul_le_mul_of_nonneg_right hscaled (le_of_lt (mul_pos hu0 hv0))
    have hl : (16201 / 20000) * (gFun a + gFun b) * (u * v) =
        (16201 / 20000) * (v * binEnt u + u * binEnt v) := by
      rw [← hu_g, ← hv_g]; field_simp [ne_of_gt hu0, ne_of_gt hv0]
    have hr : ((41 / 50) * gFun (a + b) +
        (9 / 50) * (Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) / (u * v))) * (u * v) =
        (41 / 50) * binEnt (u * v) + (9 / 50) * Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) := by
      rw [← huv_g]; field_simp [ne_of_gt hu0, ne_of_gt hv0]
    linarith

lemma ineq2_boundary2 {u v : ℝ} (hu : 199 / 200 ≤ u) (huv : u ≤ v) (hv1 : v < 1) :
    (16201 / 20000) * (v * binEnt u + u * binEnt v) ≤
      (41 / 50) * binEnt (u * v) + (9 / 50) * Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) := by
  let x := 1 - u
  let y := 1 - v
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hy0 : 0 < y := by dsimp [y]; linarith
  have hyx : y ≤ x := by dsimp [x, y]; linarith
  have hx200 : x ≤ 1 / 200 := by dsimp [x]; linarith
  let s := Real.sqrt (y / x)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (div_pos hy0 hx0)
  have hs_sq : s ^ 2 = y / x := Real.sq_sqrt (le_of_lt (div_pos hy0 hx0))
  have hs1 : s ≤ 1 := by
    have : s ^ 2 ≤ 1 ^ 2 := by rw [hs_sq, one_pow, div_le_one hx0]; exact hyx
    nlinarith [sq_nonneg (s - 1)]
  have hy_eq : y = s ^ 2 * x := by rw [hs_sq]; field_simp [ne_of_gt hx0]
  let L := -Real.log x
  have hL : 529 / 100 ≤ L := by
    have h200 : (200 : ℝ) ≤ 1 / x := by rw [le_div_iff₀ hx0]; linarith
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 200) h200
    have hnat : logPosNat 200 1 = some (529831648, 529832099) := by decide
    have hbound := (logPosNat_sound (p := 200) (q := 1) (by omega) (by omega) hnat).1
    rw [Nat.cast_ofNat, Nat.cast_one, div_one] at hbound
    have hSval : (S : ℝ) = 100000000 := by unfold S; norm_num
    rw [hSval] at hbound
    rw [Real.log_div one_ne_zero (ne_of_gt hx0), Real.log_one, zero_sub] at hl
    dsimp [L]; linarith
  have hln2 : Real.log 2 ≤ 7 / 10 := by
    have h := ln2_bounds.2
    have hSval : (S : ℝ) = 100000000 := by unfold S; norm_num
    have hLval : (LN2_HI : ℝ) = 69314763 := by unfold LN2_HI; norm_num
    rw [hSval, hLval] at h; linarith
  -- Elementary binEnt bounds: z*(1 - log z - z) ≤ binEnt(1 - z) ≤ z*(1 - log z)
  have hbin_lo : ∀ z : ℝ, 0 < z → z < 1 → z * (1 - Real.log z - z) ≤ binEnt (1 - z) := fun z hz0 hz1 => by
    rw [binEnt_symm, binEnt_eq_of_Ioo hz0 hz1]
    have h1 : Real.log (1 - z) ≤ -z := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 - z by linarith); linarith
    nlinarith
  have hbin_hi : ∀ z : ℝ, 0 < z → z < 1 → binEnt (1 - z) ≤ z * (1 - Real.log z) := fun z hz0 hz1 => by
    rw [binEnt_symm, binEnt_eq_of_Ioo hz0 hz1]
    have h1 : -Real.log (1 - z) ≤ z / (1 - z) := by
      have ha := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 - z by linarith))
      rw [Real.log_inv] at ha
      have hb : (1 - z)⁻¹ - 1 = z / (1 - z) := by field_simp [show 1 - z ≠ 0 by linarith]; ring
      linarith
    have h2 : (1 - z) * (-Real.log (1 - z)) ≤ z := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - z by linarith)
      rwa [mul_div_cancel₀ _ (show 1 - z ≠ 0 by linarith)] at this
    linarith
  -- 1. Lower bound on binEnt (u * v)
  let zuv := 1 - u * v
  have hzuv_eq : zuv = x + y - x * y := by dsimp [zuv, x, y]; ring
  have hzuv_hi : zuv ≤ (1 + s ^ 2) * x := by
    rw [hzuv_eq, hy_eq]
    have hnn : 0 ≤ x * (s ^ 2 * x) := mul_nonneg (le_of_lt hx0) (mul_nonneg (sq_nonneg s) (le_of_lt hx0))
    linarith only [hnn]
  have hzuv_lo : (199 / 200) * (1 + s ^ 2) * x ≤ zuv := by
    rw [hzuv_eq, hy_eq]
    have h1 : s ^ 2 * x ≤ (1 / 200) * (1 + s ^ 2) := by nlinarith only [hx0, hx200, sq_nonneg s]
    have hxy : x * (s ^ 2 * x) ≤ (1 / 200) * (1 + s ^ 2) * x := by nlinarith only [h1, hx0]
    linarith only [hxy]
  have hzuv0 : 0 < zuv := by linarith only [hzuv_lo, mul_pos (show (0 : ℝ) < (199 / 200) * (1 + s ^ 2) by positivity) hx0]
  have hzuv1 : zuv < 1 := by nlinarith only [hzuv_hi, hx0, hx200, hs0, hs1]
  have hlog_zuv : Real.log zuv ≤ Real.log (1 + s ^ 2) + Real.log x := by
    rw [← Real.log_mul (by positivity) (ne_of_gt hx0)]
    exact Real.log_le_log hzuv0 hzuv_hi
  have hlog_1s2 : Real.log (1 + s ^ 2) ≤ s ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + s ^ 2 by positivity); linarith
  have hhuv_lo : (199 / 200) * (1 + s ^ 2) * x * (L + 99 / 100 - s ^ 2) ≤ binEnt (u * v) := by
    have h1 := hbin_lo zuv hzuv0 hzuv1
    have h2 : 1 - zuv = u * v := by dsimp [zuv]; ring
    rw [h2] at h1
    have hfac : L + 99 / 100 - s ^ 2 ≤ 1 - Real.log zuv - zuv := by
      have hzuv_small : zuv ≤ 1 / 100 := by nlinarith only [hzuv_hi, hx0, hx200, hs0, hs1]
      dsimp [L]; linarith only [hlog_zuv, hlog_1s2, hzuv_small]
    have hfac_nn : 0 ≤ L + 99 / 100 - s ^ 2 := by nlinarith only [hL, hs0, hs1]
    have hmul : (199 / 200) * (1 + s ^ 2) * x * (L + 99 / 100 - s ^ 2) ≤
        zuv * (1 - Real.log zuv - zuv) :=
      mul_le_mul hzuv_lo hfac hfac_nn (le_of_lt hzuv0)
    linarith only [h1, hmul]
  -- 2. Lower bound on sqrt(binEnt (Kcub u u) * binEnt (Kcub v v))
  have hKdiag_lb' : ∀ w : ℝ, 199 / 200 ≤ w → w < 1 → 1 - w ≤ x →
      (199 / 100) * (1 - w) * (L + 29 / 100) ≤ binEnt (Kcub w w) := fun w hw199 hw1 hwx => by
    let t := 1 - w
    have ht0 : 0 < t := by dsimp [t]; linarith only [hw1]
    have ht200 : t ≤ 1 / 200 := by dsimp [t]; linarith only [hw199]
    let z := 1 - Kcub w w
    have hz_hi : z ≤ 2 * t := by
      dsimp [z, t]; unfold Kcub fCub
      have hid : 2 * (1 - w) - (1 - (w * w + w ^ 2 * (1 - w) * (w ^ 2 * (1 - w)))) =
          (1 - w) ^ 2 * (1 + w ^ 4) := by ring
      have hnn : 0 ≤ (1 - w) ^ 2 * (1 + w ^ 4) := by positivity
      linarith only [hid, hnn]
    have hz_lo : (199 / 100) * t ≤ z := by
      dsimp [z, t]; unfold Kcub fCub
      have hw4 : w ^ 4 ≤ 1 := pow_le_one₀ (by linarith only [hw199]) (le_of_lt hw1)
      have h1 : 1 - (w * w + w ^ 2 * (1 - w) * (w ^ 2 * (1 - w))) =
          (1 - w) * (2 - (1 - w) * (1 + w ^ 4)) := by ring
      have h2 : (1 - w) * (1 + w ^ 4) ≤ (1 / 200) * 2 := by nlinarith only [hw199, hw1, hw4]
      nlinarith only [h1, h2, hw1]
    have hz0 : 0 < z := by linarith only [hz_lo, ht0]
    have hz1 : z < 1 := by linarith only [hz_hi, ht200]
    have h1 := hbin_lo z hz0 hz1
    have h2 : 1 - z = Kcub w w := by dsimp [z]; ring
    rw [h2] at h1
    have hlog_z : Real.log z ≤ Real.log 2 + Real.log x := by
      rw [← Real.log_mul (by norm_num) (ne_of_gt hx0)]
      exact Real.log_le_log hz0 (by linarith only [hz_hi, hwx])
    have hfac : L + 29 / 100 ≤ 1 - Real.log z - z := by dsimp [L]; linarith only [hlog_z, hln2, hz_hi, ht200]
    have hmul : (199 / 100) * t * (L + 29 / 100) ≤ z * (1 - Real.log z - z) :=
      mul_le_mul hz_lo hfac (by linarith only [hL]) (le_of_lt hz0)
    linarith only [h1, hmul]
  have hKu := hKdiag_lb' u hu (by linarith) le_rfl
  have hKv := hKdiag_lb' v (by linarith) hv1 hyx
  have hsqrt_K : (199 / 100) * s * x * (L + 29 / 100) ≤
      Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) := by
    apply Real.le_sqrt_of_sq_le
    have hsq : ((199 / 100) * s * x * (L + 29 / 100)) ^ 2 =
        ((199 / 100) * x * (L + 29 / 100)) * ((199 / 100) * y * (L + 29 / 100)) := by
      rw [hy_eq]; ring
    rw [hsq]
    exact mul_le_mul hKu hKv (by positivity)
      (binEnt_nonneg (le_of_lt (Kcub_pos (by linarith) (by linarith) (by linarith) (by linarith)))
        (le_of_lt (Kcub_lt_one (by linarith) (by linarith) (by linarith) (by linarith))))
  -- 3. Upper bound on v * binEnt u + u * binEnt v
  have hhu_hi : binEnt u ≤ x * (L + 1) := by
    have h1 := hbin_hi x hx0 (by linarith)
    have h2 : 1 - x = u := by dsimp [x]; ring
    rw [h2] at h1; dsimp [L]; linarith
  have hhv_hi : binEnt v ≤ x * (s ^ 2 * (L + 1) + 2 * s * (1 - s)) := by
    have h1 := hbin_hi y hy0 (by linarith)
    have h2 : 1 - y = v := by dsimp [y]; ring
    rw [h2] at h1
    have hlogy : Real.log y = 2 * Real.log s + Real.log x := by
      rw [hy_eq, Real.log_mul (ne_of_gt (sq_pos_of_pos hs0)) (ne_of_gt hx0), Real.log_pow]; push_cast; ring
    have hmlogs : -Real.log s ≤ 1 / s - 1 := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)
      rw [Real.log_inv, ← one_div] at this; linarith
    have hs2_mlogs : s ^ 2 * (-Real.log s) ≤ s * (1 - s) := by
      have := mul_le_mul_of_nonneg_left hmlogs (sq_nonneg s)
      have hrew : s ^ 2 * (1 / s - 1) = s * (1 - s) := by field_simp [ne_of_gt hs0]
      linarith
    rw [hlogy, hy_eq] at h1
    have hrew : s ^ 2 * x * (1 - (2 * Real.log s + Real.log x)) =
        x * (s ^ 2 * (L + 1) + 2 * (s ^ 2 * (-Real.log s))) := by dsimp [L]; ring
    rw [hrew] at h1
    nlinarith
  have hrhs_hi : v * binEnt u + u * binEnt v ≤ x * ((1 + s ^ 2) * (L + 1) + 2 * s * (1 - s)) := by
    have hv_le : v * binEnt u ≤ 1 * binEnt u :=
      mul_le_mul_of_nonneg_right (le_of_lt hv1) (binEnt_nonneg (by linarith) (by linarith))
    have hu_le : u * binEnt v ≤ 1 * binEnt v :=
      mul_le_mul_of_nonneg_right (by linarith) (binEnt_nonneg (by linarith) (le_of_lt hv1))
    linarith
  -- 4. Pure polynomial margin in s ∈ (0, 1] and L ≥ 529/100
  have hpoly : (16201 / 20000) * ((1 + s ^ 2) * (L + 1) + 2 * s * (1 - s)) ≤
      (41 / 50) * (199 / 200) * (1 + s ^ 2) * (L + 99 / 100 - s ^ 2) +
        (9 / 50) * (199 / 100) * s * (L + 29 / 100) := by
    have hL_diff : 0 ≤ ((41 / 50) * (199 / 200) - 16201 / 20000) * (1 + s ^ 2) * (L - 529 / 100) +
        (9 / 50) * (199 / 100) * s * (L - 529 / 100) := by nlinarith [sq_nonneg s]
    have hbase : 0 ≤ (41 / 50) * (199 / 200) * (1 + s ^ 2) * (529 / 100 + 99 / 100 - s ^ 2) +
        (9 / 50) * (199 / 100) * s * (529 / 100 + 29 / 100) -
        (16201 / 20000) * ((1 + s ^ 2) * (529 / 100 + 1) + 2 * s * (1 - s)) := by
      have hid : (41 / 50) * (199 / 200) * (1 + s ^ 2) * (529 / 100 + 99 / 100 - s ^ 2) +
          (9 / 50) * (199 / 100) * s * (529 / 100 + 29 / 100) -
          (16201 / 20000) * ((1 + s ^ 2) * (529 / 100 + 1) + 2 * s * (1 - s)) =
          (286375 / 10000000) + (378656 / 1000000) * s + (169375 / 10000000) * s ^ 2 +
            (8159 / 10000) * s ^ 2 * (1 - s ^ 2) := by ring
      rw [hid]
      have h1s2 : 0 ≤ 1 - s ^ 2 := by nlinarith only [hs0, hs1]
      nlinarith only [sq_nonneg s, hs0, h1s2]
    linarith only [hL_diff, hbase]
  have hscaled := mul_le_mul_of_nonneg_left hpoly (le_of_lt hx0)
  linarith only [hscaled, hhuv_lo, hsqrt_K, hrhs_hi]

lemma ineq2_boundary3 {u v : ℝ} (hu0 : 0 < u) (hu : u ≤ 199 / 200)
    (hv : 9996 / 10000 ≤ v) (hv1 : v < 1) :
    (16201 / 20000) * (v * binEnt u + u * binEnt v) ≤
      (41 / 50) * binEnt (u * v) + (9 / 50) * Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) := by
  apply quad_ratio_small hu0 (by linarith) (by linarith) hv1
  have ha_ge : Real.log ((200 : ℝ) / 199) ≤ -Real.log u := by
    have h1 : (200 : ℝ) / 199 ≤ 1 / u := by rw [div_le_div_iff₀ (by norm_num) hu0]; linarith
    have hl := Real.log_le_log (by norm_num) h1
    rw [Real.log_div one_ne_zero (ne_of_gt hu0), Real.log_one, zero_sub] at hl; exact hl
  have hb_le : -Real.log v ≤ Real.log ((10000 : ℝ) / 9996) := by
    have hv0 : 0 < v := by linarith
    have h1 : 1 / v ≤ (10000 : ℝ) / 9996 := by rw [div_le_div_iff₀ hv0 (by norm_num)]; linarith
    have hl := Real.log_le_log (div_pos one_pos hv0) h1
    rw [Real.log_div one_ne_zero (ne_of_gt hv0), Real.log_one, zero_sub] at hl; exact hl
  have hna : gNat 199 200 = some (3163721, 3163745) := by decide
  have hnb : gNat 9996 10000 = some (353094, 353115) := by decide
  have hsa := (gNat_sound (p := 199) (q := 200) (by omega) (by omega) hna).1
  have hsb := (gNat_sound (p := 9996) (q := 10000) (by omega) (by omega) hnb).2
  have hSval : (S : ℝ) = 100000000 := by unfold S; norm_num
  rw [hSval] at hsa hsb
  have hga := gFun_mono (Real.log_pos (by norm_num : (1 : ℝ) < (200 : ℝ) / 199)) ha_ge
  have hb_pos : 0 < -Real.log v := by linarith [Real.log_neg (show 0 < v by linarith) hv1]
  have hgb := gFun_mono hb_pos hb_le
  norm_num at hsa hsb hga hgb ⊢
  linarith only [hsa, hsb, hga, hgb]

/- #### 2D Pure-`Nat` Branch-and-Bound Certificate on $[1/1000, 199/200] \times [1/1000, 9996/10000]$ -/

inductive BoxTree
  | skip
  | leaf1 (ra0 ra1 rb0 rb1 : ℕ)
  | leaf2 (sa sb : ℕ)
  | splitU (p q : ℕ) (lo hi : BoxTree)
  | splitV (p q : ℕ) (lo hi : BoxTree)

def boxOkCommon (u0p u0q u1p u1q v0p v0q v1p v1q ra0 ra1 rb0 rb1 : ℕ) : Bool :=
  let ump := u0p * u1q + u1p * u0q; let umq := 2 * u0q * u1q
  let vmp := v0p * v1q + v1p * v0q; let vmq := 2 * v0q * v1q
  match gNat (u1p * v1p) (u1q * v1q), gNat (u0p * v0p) (u0q * v0q),
        logPosNat (u1p * u0q) (u1q * u0p), logPosNat (v1p * v0q) (v1q * v0p),
        gNat ump umq, gpNat ump umq, gNat vmp vmq, gpNat vmp vmq,
        logPosNat (u1p * umq) (u1q * ump), logPosNat (ump * u0q) (umq * u0p),
        logPosNat (v1p * vmq) (v1q * vmp), logPosNat (vmp * v0q) (vmq * v0p) with
  | some (gs0Lo, _), some (gs1Lo, _),
    some (waLo, waHi), some (wbLo, wbHi),
    some (_, gamHi), some (gpamLo, gpamHi), some (_, gbmHi), some (gpbmLo, gpbmHi),
    some (d1aLo, _), some (_, d0aHi), some (d1bLo, _), some (_, d0bHi) =>
    let subA := (gpamLo * d1aLo) / S
    let subB := (gpbmLo * d1bLo) / S
    let gta0Hi := gamHi - subA
    let gta1Hi := gamHi + cnat (gpamHi * d0aHi) S
    let gtb0Hi := gbmHi - subB
    let gtb1Hi := gbmHi + cnat (gpbmHi * d0bHi) S
    let gs01 := if gs1Lo ≥ gs0Lo && waHi + wbLo > 0 then
                  gs0Lo + ((gs1Lo - gs0Lo) * wbLo) / (waHi + wbLo)
                else gs1Lo
    let gs10 := if gs1Lo ≥ gs0Lo && waLo + wbHi > 0 then
                  gs0Lo + ((gs1Lo - gs0Lo) * waLo) / (waLo + wbHi)
                else gs1Lo
    decide (subA ≤ gamHi ∧ subB ≤ gbmHi ∧
      16400 * gs0Lo + 3600 * ((ra0 * rb0) / S) > 16201 * (gta0Hi + gtb0Hi) ∧
      16400 * gs1Lo + 3600 * ((ra1 * rb1) / S) > 16201 * (gta1Hi + gtb1Hi) ∧
      16400 * gs01  + 3600 * ((ra0 * rb1) / S) > 16201 * (gta0Hi + gtb1Hi) ∧
      16400 * gs10  + 3600 * ((ra1 * rb0) / S) > 16201 * (gta1Hi + gtb0Hi))
  | _, _, _, _, _, _, _, _, _, _, _, _ => false

def boxOk1 (u0p u0q u1p u1q v0p v0q v1p v1q ra0 ra1 rb0 rb1 : ℕ) : Bool :=
  match gNat u1p u1q, gNat u0p u0q, gNat v1p v1q, gNat v0p v0q with
  | some (ga0, _), some (ga1, _), some (gb0, _), some (gb1, _) =>
    decide (5 * ra0 * ra0 ≤ 8 * S * ga0 ∧ 5 * ra1 * ra1 ≤ 8 * S * ga1 ∧
            5 * rb0 * rb0 ≤ 8 * S * gb0 ∧ 5 * rb1 * rb1 ≤ 8 * S * gb1) &&
      boxOkCommon u0p u0q u1p u1q v0p v0q v1p v1q ra0 ra1 rb0 rb1
  | _, _, _, _ => false

def boxOk2 (u0p u0q u1p u1q v0p v0q v1p v1q sa sb : ℕ) : Bool :=
  match hKdiagLoNat u0p u0q, hKdiagLoNat u1p u1q, hKdiagLoNat v0p v0q, hKdiagLoNat v1p v1q,
        logPosNat (u1p * u0q) (u1q * u0p), logPosNat (v1p * v0q) (v1q * v0p) with
  | some ha0, some ha1, some hb0, some hb1, some (waLo, _), some (wbLo, _) =>
    let ra0 := (sa * u1q) / u1p
    let ra1 := (ra0 * (S + waLo)) / S
    let rb0 := (sb * v1q) / v1p
    let rb1 := (rb0 * (S + wbLo)) / S
    decide (sa * sa ≤ S * min ha0 ha1 ∧ sb * sb ≤ S * min hb0 hb1) &&
      boxOkCommon u0p u0q u1p u1q v0p v0q v1p v1q ra0 ra1 rb0 rb1
  | _, _, _, _, _, _ => false

def checkBox (t : BoxTree) (u0p u0q u1p u1q v0p v0q v1p v1q : ℕ) : Bool :=
  match t with
  | .skip => decide (v1p * u0q ≤ u0p * v1q)
  | .leaf1 ra0 ra1 rb0 rb1 => boxOk1 u0p u0q u1p u1q v0p v0q v1p v1q ra0 ra1 rb0 rb1
  | .leaf2 sa sb => boxOk2 u0p u0q u1p u1q v0p v0q v1p v1q sa sb
  | .splitU mp mq lo hi =>
    decide (0 < mq ∧ u0p * mq < mp * u0q ∧ mp * u1q < u1p * mq) &&
      checkBox lo u0p u0q mp mq v0p v0q v1p v1q &&
      checkBox hi mp mq u1p u1q v0p v0q v1p v1q
  | .splitV mp mq lo hi =>
    decide (0 < mq ∧ v0p * mq < mp * v0q ∧ mp * v1q < v1p * mq) &&
      checkBox lo u0p u0q u1p u1q v0p v0q mp mq &&
      checkBox hi u0p u0q u1p u1q mp mq v1p v1q

def boxCert : BoxTree := (.splitV 5 158 (.splitU 3 95 (.leaf1 266512439 355690877 266448152 355690877) (.splitV 1 178 .skip (.splitU 14 79 (.leaf1 205369069 266512439 266448152 314425587) .skip))) (.splitU 3 95 (.splitV 29 163 (.leaf1 266512439 355690877 205200191 266448152) (.splitU 1 178 (.splitV 35 83 (.leaf1 314425587 355690877 160725388 205200191) (.splitU 1 422 (.splitV 87 134 (.leaf1 335709607 355690877 126359860 160725388) (.splitU 1 650 (.splitV 108 131 (.leaf1 345859994 355690877 94957531 126359860) (.leaf1 345859994 355690877 7516318 94957531)) (.splitU 1 512 (.splitV 108 131 (.leaf1 340290112 345859994 94957531 126359860) (.leaf1 340290112 345859994 7516318 94957531)) (.splitV 108 131 (.leaf1 335709607 340290112 94957531 126359860) (.leaf1 335709607 340290112 7516318 94957531))))) (.splitU 1 200 (.splitV 87 134 (.leaf1 317384460 335709607 126359860 160725388) (.splitU 2 581 (.splitV 108 131 (.leaf1 326677119 335709607 94957531 126359860) (.leaf1 326677119 335709607 7516318 94957531)) (.splitV 108 131 (.leaf1 317384460 326677119 94957531 126359860) (.leaf1 317384460 326677119 7516318 94957531)))) (.splitV 87 134 (.leaf1 314425587 317384460 126359860 160725388) (.splitV 108 131 (.leaf1 314425587 317384460 94957531 126359860) (.leaf1 314425587 317384460 7516318 94957531)))))) (.splitU 1 75 (.splitV 35 83 (.leaf1 291500641 314425587 160725388 205200191) (.splitU 1 116 (.splitV 87 134 (.leaf1 303295633 314425587 126359860 160725388) (.splitV 108 131 (.leaf1 303295633 314425587 94957531 126359860) (.leaf1 303295633 314425587 7516318 94957531))) (.splitV 87 134 (.leaf1 291500641 303295633 126359860 160725388) (.splitU 1 91 (.splitV 108 131 (.leaf1 296791958 303295633 94957531 126359860) (.leaf1 296791958 303295633 7516318 94957531)) (.splitV 108 131 (.leaf1 291500641 296791958 94957531 126359860) (.leaf1 291500641 296791958 7516318 94957531)))))) (.splitV 35 83 (.leaf1 266512439 291500641 160725388 205200191) (.splitV 87 134 (.leaf1 266512439 291500641 126359860 160725388) (.splitU 4 195 (.splitV 108 131 (.leaf1 279324233 291500641 94957531 126359860) (.leaf1 279324233 291500641 7516318 94957531)) (.splitV 108 131 (.leaf1 266512439 279324233 94957531 126359860) (.leaf1 266512439 279324233 7516318 94957531)))))))) (.splitV 29 163 (.splitU 14 79 (.leaf1 205369069 266512439 205200191 266448152) (.splitV 3 40 .skip (.splitU 76 181 (.leaf1 161001049 205369069 205200191 238387645) .skip))) (.splitU 14 79 (.splitV 35 83 (.leaf1 205369069 266512439 160725388 205200191) (.splitU 11 147 (.splitV 87 134 (.leaf1 238466821 266512439 126359860 160725388) (.splitU 7 144 (.splitV 108 131 (.leaf1 252956694 266512439 94957531 126359860) (.leaf1 252956694 266512439 7516318 94957531)) (.splitV 108 131 (.leaf1 238466821 252956694 94957531 126359860) (.leaf1 238466821 252956694 7516318 94957531)))) (.splitV 87 134 (.leaf1 205369069 238466821 126359860 160725388) (.splitU 19 165 (.splitV 108 131 (.leaf1 222767448 238466821 94957531 126359860) (.splitU 19 200 (.splitU 9 106 (.splitV 114 125 (.leaf1 234008738 238466821 72291550 94957531) (.leaf1 234008738 238466821 7516318 72291550)) (.splitV 114 125 (.leaf1 229949482 234008738 72291550 94957531) (.leaf1 229949482 234008738 7516318 72291550))) (.splitV 114 125 (.leaf1 222767448 229949482 72291550 94957531) (.leaf1 222767448 229949482 7516318 72291550)))) (.splitV 108 131 (.leaf1 205369069 222767448 94957531 126359860) (.splitU 25 171 (.splitU 23 176 (.splitV 114 125 (.leaf1 217866013 222767448 72291550 94957531) (.leaf1 217866013 222767448 7516318 72291550)) (.splitV 114 125 (.leaf1 213385647 217866013 72291550 94957531) (.leaf1 213385647 217866013 7516318 72291550))) (.splitV 114 125 (.leaf1 205369069 213385647 72291550 94957531) (.leaf1 205369069 213385647 7516318 72291550)))))))) (.splitV 35 83 (.splitU 76 181 (.splitV 43 157 (.leaf1 161001049 205369069 185193626 205200191) (.splitU 3 11 (.leaf1 185407316 205369069 160725388 185193626) (.splitV 8 23 (.leaf1 161001049 185407316 172395330 185193626) (.leaf1 161001049 185407316 160725388 172395330)))) (.splitV 43 157 .skip (.splitU 53 82 (.splitV 8 23 .skip (.splitU 105 197 (.splitU 91 191 (.leaf1 152447550 161001049 160725388 172395330) .skip) .skip)) .skip))) (.splitU 76 181 (.splitV 87 134 (.splitU 3 11 (.leaf1 185407316 205369069 126359860 160725388) (.splitV 83 155 (.splitU 62 179 (.leaf1 172634483 185407316 143650935 160725388) (.splitV 67 140 (.leaf1 161001049 172634483 152128750 160725388) (.leaf1 161001049 172634483 143650935 152128750))) (.splitU 62 179 (.leaf1 172634483 185407316 126359860 143650935) (.splitV 93 157 (.splitU 59 154 (.leaf1 166721247 172634483 135125772 143650935) (.leaf1 161001049 166721247 135125772 143650935)) (.leaf1 161001049 172634483 126359860 135125772))))) (.splitU 3 11 (.splitV 108 131 (.leaf1 185407316 205369069 94957531 126359860) (.splitU 9 40 (.splitU 36 179 (.splitV 114 125 (.leaf1 199831689 205369069 72291550 94957531) (.leaf1 199831689 205369069 7516318 72291550)) (.splitV 114 125 (.leaf1 194714836 199831689 72291550 94957531) (.leaf1 194714836 199831689 7516318 72291550))) (.splitV 114 125 (.leaf1 185407316 194714836 72291550 94957531) (.leaf1 185407316 194714836 7516318 72291550)))) (.splitV 108 131 (.splitU 62 179 (.leaf1 172634483 185407316 94957531 126359860) (.splitV 14 19 (.leaf1 161001049 172634483 111869026 126359860) (.leaf1 161001049 172634483 94957531 111869026))) (.splitU 62 179 (.splitU 13 42 (.splitV 114 125 (.leaf1 178837931 185407316 72291550 94957531) (.leaf1 178837931 185407316 7516318 72291550)) (.splitV 114 125 (.leaf1 172634483 178837931 72291550 94957531) (.leaf1 172634483 178837931 7516318 72291550))) (.splitV 114 125 (.leaf1 161001049 172634483 72291550 94957531) (.leaf1 161001049 172634483 7516318 72291550)))))) (.splitV 87 134 (.splitU 53 82 (.splitV 83 155 (.splitU 105 197 (.splitV 67 140 (.splitU 91 191 (.splitV 9 20 (.leaf1 152447550 161001049 156419790 160725388) (.splitU 82 183 (.leaf1 156708697 161001049 152128750 156419790) (.splitV 13 28 (.leaf1 152447550 156708697 154269001 156419790) (.splitU 49 106 (.leaf1 154572650 156708697 152128750 154269001) (.leaf2 73177414 73344370))))) (.splitV 9 20 .skip (.splitU 54 107 (.splitV 13 28 .skip (.splitU 26 53 (.leaf2 74321356 73344370) .skip)) .skip))) (.splitU 91 191 (.splitU 82 183 (.splitV 36 71 (.leaf1 156708697 161001049 147883428 152128750) (.splitU 23 53 (.leaf1 158850594 161001049 143650935 147883428) (.leaf2 70708364 76574811))) (.splitV 36 71 (.splitU 49 106 (.splitV 69 140 (.leaf2 71971211 74487945) (.leaf2 71971211 75567371)) (.splitV 69 140 (.leaf2 73177414 74487945) (.leaf2 73177414 75567371))) (.splitU 49 106 (.splitV 49 94 (.leaf2 71971211 76574811) (.leaf2 71971211 77520257)) (.splitV 49 94 (.leaf2 73177414 76574811) (.leaf2 73177414 77520257))))) (.splitV 36 71 (.splitU 54 107 (.splitV 69 140 (.splitU 26 53 (.leaf2 74321356 74487945) (.leaf2 75398611 74487945)) (.splitU 26 53 (.leaf2 74321356 75567371) (.leaf2 75398611 75567371))) (.splitV 69 140 .skip (.splitU 55 106 (.leaf2 76411041 75567371) .skip))) (.splitU 54 107 (.splitU 26 53 (.splitV 49 94 (.leaf2 74321356 76574811) (.leaf2 74321356 77520257)) (.splitV 49 94 (.leaf2 75398611 76574811) (.leaf2 75398611 77520257))) (.splitU 55 106 (.splitV 49 94 (.leaf2 76411041 76574811) (.leaf2 76411041 77520257)) (.splitV 49 94 (.leaf2 77364930 76574811) (.leaf2 77364930 77520257))))))) (.splitV 67 140 .skip (.splitU 102 173 (.splitV 36 71 .skip (.splitU 87 155 (.splitV 49 94 .skip (.splitU 29 53 (.leaf2 78248614 77520257) .skip)) .skip)) .skip))) (.splitU 105 197 (.splitU 91 191 (.splitV 93 157 (.splitU 82 183 (.splitV 75 133 (.splitU 23 53 (.leaf1 158850594 161001049 139407587 143650935) (.leaf2 70708364 78397439)) (.splitU 23 53 (.leaf1 158850594 161001049 135125772 139407587) (.leaf2 70708364 79948558))) (.splitV 75 133 (.splitU 49 106 (.leaf2 71971211 78397439) (.splitV 94 171 (.leaf2 73177414 78397439) (.leaf2 73177414 79207987))) (.splitU 49 106 (.leaf2 71971211 79948558) (.leaf2 73177414 79948558)))) (.splitU 82 183 (.splitV 113 182 (.leaf1 156708697 161001049 130773604 135125772) (.leaf1 156708697 161001049 126359860 130773604)) (.splitV 113 182 (.splitU 49 106 (.leaf2 71971211 81219938) (.leaf2 73177414 81219938)) (.splitU 49 106 (.leaf1 154572650 156708697 126359860 130773604) (.leaf2 73177414 82200445))))) (.splitV 93 157 (.splitU 54 107 (.splitV 75 133 (.splitU 26 53 (.splitV 94 171 (.leaf2 74321356 78397439) (.leaf2 74321356 79207987)) (.splitV 94 171 (.leaf2 75398611 78397439) (.leaf2 75398611 79207987))) (.splitU 26 53 (.splitV 37 64 (.leaf2 74321356 79948558) (.leaf2 74321356 80619706)) (.splitV 37 64 (.leaf2 75398611 79948558) (.leaf2 75398611 80619706)))) (.splitV 75 133 (.splitU 55 106 (.splitV 94 171 (.leaf2 76411041 78397439) (.leaf2 76411041 79207987)) (.splitV 94 171 (.leaf2 77364930 78397439) (.leaf2 77364930 79207987))) (.splitU 55 106 (.splitV 37 64 (.leaf2 76411041 79948558) (.leaf2 76411041 80619706)) (.splitV 37 64 (.leaf2 77364930 79948558) (.leaf2 77364930 80619706))))) (.splitU 54 107 (.splitV 113 182 (.splitU 26 53 (.leaf2 74321356 81219938) (.leaf2 75398611 81219938)) (.splitU 26 53 (.leaf2 74321356 82200445) (.leaf2 75398611 82200445))) (.splitV 113 182 (.splitU 55 106 (.splitV 91 150 (.leaf2 76411041 81219938) (.leaf2 76411041 81749553)) (.splitV 91 150 (.leaf2 77364930 81219938) (.leaf2 77364930 81749553))) (.splitU 55 106 (.leaf2 76411041 82200445) (.leaf2 77364930 82200445)))))) (.splitU 102 173 (.splitV 93 157 (.splitV 75 133 (.splitU 87 155 (.splitU 29 53 (.splitV 94 171 (.leaf2 78248614 78397439) (.leaf2 78248614 79207987)) (.splitV 94 171 (.leaf2 79068384 78397439) (.splitV 49 88 (.leaf2 79068384 79207987) (.leaf2 79068384 79587434)))) (.splitV 94 171 .skip (.splitU 103 179 (.splitV 49 88 .skip (.leaf2 79817193 79587434)) .skip))) (.splitU 87 155 (.splitU 29 53 (.splitV 37 64 (.splitU 101 187 (.leaf2 78248614 79948558) (.leaf2 78668371 79948558)) (.splitU 101 187 (.leaf2 78248614 80619706) (.leaf2 78668371 80619706))) (.splitV 37 64 (.splitU 46 83 (.leaf2 79068384 79948558) (.leaf2 79450625 79948558)) (.splitU 46 83 (.leaf2 79068384 80619706) (.leaf2 79450625 80619706)))) (.splitV 37 64 (.splitU 103 179 (.splitV 113 198 (.leaf2 79817193 79948558) (.leaf2 79817193 80278316)) (.splitV 113 198 .skip (.leaf2 80497416 80278316))) (.splitU 103 179 (.splitU 79 139 (.leaf2 79817193 80619706) (.leaf2 80165569 80619706)) (.splitU 60 103 (.leaf2 80497416 80619706) (.leaf2 80812978 80619706)))))) (.splitU 87 155 (.splitV 113 182 (.splitU 29 53 (.splitV 91 150 (.leaf2 78248614 81219938) (.leaf2 78248614 81749553)) (.splitV 91 150 (.splitU 46 83 (.leaf2 79068384 81219938) (.leaf2 79450625 81219938)) (.splitU 46 83 (.leaf2 79068384 81749553) (.leaf2 79450625 81749553)))) (.splitU 29 53 (.splitV 87 137 (.leaf2 78248614 82200445) (.leaf2 78248614 82573251)) (.splitV 87 137 (.splitU 46 83 (.leaf2 79068384 82200445) (.leaf2 79450625 82200445)) (.leaf2 79068384 82573251)))) (.splitV 113 182 (.splitU 103 179 (.splitV 91 150 (.splitU 79 139 (.leaf2 79817193 81219938) (.leaf2 80165569 81219938)) (.splitU 79 139 (.leaf2 79817193 81749553) (.leaf2 80165569 81749553))) (.splitV 91 150 (.splitU 60 103 (.leaf2 80497416 81219938) (.leaf2 80812978 81219938)) (.splitU 60 103 (.leaf2 80497416 81749553) (.leaf2 80812978 81749553)))) (.splitU 103 179 (.splitV 87 137 (.splitU 79 139 (.leaf2 79817193 82200445) (.leaf2 80165569 82200445)) (.splitU 79 139 (.leaf2 79817193 82573251) (.leaf2 80165569 82573251))) (.splitV 87 137 (.splitU 60 103 (.leaf2 80497416 82200445) (.leaf2 80812978 82200445)) (.splitU 60 103 (.leaf2 80497416 82573251) (.leaf2 80812978 82573251))))))) (.splitV 93 157 (.splitV 75 133 .skip (.splitU 55 89 (.splitV 37 64 .skip (.splitU 32 53 (.splitV 103 176 .skip (.leaf2 81109158 80928310)) .skip)) .skip)) (.splitU 55 89 (.splitV 113 182 (.splitV 91 150 (.splitU 32 53 (.splitV 3 5 (.splitU 108 181 (.leaf2 81109158 81219938) (.leaf2 81388032 81219938)) (.splitU 108 181 (.leaf2 81109158 81512151) (.leaf2 81388032 81512151))) (.splitV 3 5 .skip (.splitU 113 185 (.leaf2 81648541 81512151) .skip))) (.splitU 32 53 (.splitU 108 181 (.splitV 116 189 (.leaf2 81109158 81749553) (.leaf2 81109158 81983956)) (.splitV 116 189 (.leaf2 81388032 81749553) (.leaf2 81388032 81983956))) (.splitU 113 185 (.splitV 116 189 (.leaf2 81648541 81749553) (.leaf2 81648541 81983956)) (.splitV 116 189 (.leaf2 81888841 81749553) (.leaf2 81888841 81983956))))) (.splitU 32 53 (.splitV 87 137 (.splitU 108 181 (.leaf2 81109158 82200445) (.splitV 27 43 (.leaf2 81388032 82200445) (.leaf2 81388032 82395160))) (.splitU 108 181 (.leaf2 81109158 82573251) (.leaf2 81388032 82573251))) (.splitV 87 137 (.splitU 113 185 (.splitV 27 43 (.leaf2 81648541 82200445) (.leaf2 81648541 82395160)) (.splitV 27 43 (.leaf2 81888841 82200445) (.leaf2 81888841 82395160))) (.splitU 113 185 (.splitV 61 95 (.leaf2 81648541 82573251) (.leaf2 81648541 82730216)) (.splitV 61 95 (.leaf2 81888841 82573251) (.leaf2 81888841 82730216)))))) (.splitV 113 182 (.splitV 91 150 .skip (.splitU 55 87 (.splitV 116 189 .skip (.splitU 5 8 (.leaf2 82114563 81983956) .skip)) .skip)) (.splitU 55 87 (.splitV 87 137 (.splitU 5 8 (.splitV 27 43 (.leaf2 82114563 82200445) (.leaf2 82114563 82395160)) (.splitV 27 43 (.leaf2 82316913 82200445) (.leaf2 82316913 82395160))) (.splitU 5 8 (.splitV 61 95 (.leaf2 82114563 82573251) (.leaf2 82114563 82730216)) (.splitV 61 95 (.splitU 22 35 (.leaf2 82316913 82573251) (.leaf2 82412590 82573251)) (.splitU 22 35 (.leaf2 82316913 82730216) (.leaf2 82412590 82730216))))) (.splitV 87 137 (.splitV 27 43 .skip (.splitU 101 158 (.splitV 12 19 .skip (.leaf2 82504362 82489346)) .skip)) (.splitU 101 158 (.splitV 61 95 (.splitU 89 140 (.leaf2 82504362 82573251) (.leaf2 82589152 82573251)) (.splitU 89 140 (.leaf2 82504362 82730216) (.leaf2 82589152 82730216))) (.splitV 61 95 (.splitV 53 83 .skip (.leaf2 82668974 82653821)) (.splitV 82 127 (.leaf2 82668974 82730216) (.leaf2 82668974 82801864)))))))))))) (.splitV 83 155 .skip (.splitU 151 184 (.splitU 11 15 (.splitV 93 157 .skip (.splitU 129 187 (.splitV 113 182 .skip (.splitU 133 199 (.splitV 87 137 .skip (.splitU 94 143 (.splitV 61 95 .skip (.splitU 88 135 (.splitV 82 127 .skip (.leaf2 82814809 82801864)) .skip)) .skip)) .skip)) .skip)) .skip) .skip))) (.splitU 53 82 (.splitV 108 131 (.splitU 105 197 (.splitV 14 19 (.splitU 91 191 (.splitV 70 101 (.splitU 82 183 (.leaf1 156708697 161001049 119311236 126359860) (.leaf1 152447550 156708697 119311236 126359860)) (.leaf1 152447550 161001049 111869026 119311236)) (.splitV 70 101 (.splitU 54 107 (.splitV 100 149 (.splitU 26 53 (.leaf2 74321356 82868802) (.leaf2 75398611 82868802)) (.leaf1 148236101 152447550 119311236 122879937)) (.splitV 100 149 (.splitU 55 106 (.leaf2 76411041 82868802) (.leaf2 77364930 82868802)) (.splitU 55 106 (.leaf2 76411041 83163669) (.leaf2 77364930 83163669)))) (.splitU 54 107 (.leaf1 148236101 152447550 111869026 119311236) (.splitV 143 200 (.splitU 55 106 (.leaf1 146123824 148236101 115642426 119311236) (.leaf1 144021537 146123824 115642426 119311236)) (.leaf1 144021537 148236101 111869026 115642426))))) (.splitU 91 191 (.leaf1 152447550 161001049 94957531 111869026) (.splitV 121 155 (.leaf1 144021537 152447550 103839652 111869026) (.leaf1 144021537 152447550 94957531 103839652)))) (.splitV 14 19 (.splitU 102 173 (.splitV 70 101 (.splitU 87 155 (.splitV 100 149 (.splitU 29 53 (.leaf2 78248614 82868802) (.leaf2 79068384 82868802)) (.splitU 29 53 (.leaf2 78248614 83163669) (.leaf2 79068384 83163669))) (.splitV 100 149 (.splitU 103 179 (.leaf2 79817193 82868802) (.splitV 68 103 (.splitU 60 103 (.leaf2 80497416 82868802) (.leaf2 80812978 82868802)) (.leaf2 80497416 83040935))) (.splitU 103 179 (.leaf2 79817193 83163669) (.leaf2 80497416 83163669)))) (.splitU 87 155 (.splitV 143 200 (.splitU 29 53 (.leaf2 78248614 83128759) (.leaf2 79068384 83128759)) (.leaf1 139799747 144021537 111869026 115642426)) (.splitV 143 200 (.splitU 103 179 (.leaf2 79817193 83128759) (.leaf2 80497416 83128759)) (.splitU 103 179 (.leaf2 79817193 82770695) (.leaf2 80497416 82770695))))) (.splitV 70 101 (.splitU 55 89 (.splitV 100 149 (.splitU 32 53 (.splitV 68 103 (.splitU 108 181 (.leaf2 81109158 82868802) (.leaf2 81388032 82868802)) (.splitU 108 181 (.leaf2 81109158 83040935) (.leaf2 81388032 83040935))) (.splitV 68 103 (.splitU 113 185 (.leaf2 81648541 82868802) (.leaf2 81888841 82868802)) (.splitU 113 185 (.leaf2 81648541 83040935) (.leaf2 81888841 83040935)))) (.splitU 32 53 (.splitV 103 151 (.leaf2 81109158 83163669) (.leaf2 81109158 83235651)) (.splitV 103 151 (.splitU 113 185 (.leaf2 81648541 83163669) (.leaf2 81888841 83163669)) (.leaf2 81648541 83235651)))) (.splitV 100 149 (.splitU 55 87 (.splitV 68 103 (.splitU 5 8 (.splitV 55 84 (.leaf2 82114563 82868802) (.leaf2 82114563 82961567)) (.splitV 55 84 (.leaf2 82316913 82868802) (.leaf2 82316913 82961567))) (.splitU 5 8 (.leaf2 82114563 83040935) (.leaf2 82316913 83040935))) (.splitV 68 103 (.splitU 101 158 (.splitV 55 84 (.leaf2 82504362 82868802) (.leaf2 82504362 82961567)) (.splitV 55 84 (.splitU 9 14 (.leaf2 82668974 82868802) (.leaf2 82745752 82868802)) (.splitU 9 14 (.leaf2 82668974 82961567) (.leaf2 82745752 82961567)))) (.splitU 101 158 (.splitV 133 200 (.leaf2 82504362 83040935) (.leaf2 82504362 83100993)) (.splitV 133 200 (.leaf2 82668974 83040935) (.splitU 9 14 (.leaf2 82668974 83100993) (.leaf2 82745752 83100993)))))) (.splitU 55 87 (.splitV 103 151 (.splitU 5 8 (.leaf2 82114563 83163669) (.leaf2 82316913 83163669)) (.splitU 5 8 (.leaf2 82114563 83235651) (.leaf2 82316913 83235651))) (.splitV 103 151 (.splitU 101 158 (.leaf2 82504362 83163669) (.leaf2 82668974 83163669)) (.splitU 101 158 (.leaf2 82504362 83235651) (.leaf2 82668974 83235651)))))) (.splitU 55 89 (.splitV 143 200 (.splitU 32 53 (.leaf2 81109158 83128759) (.splitV 88 125 (.leaf2 81648541 83220158) (.leaf2 81648541 83128759))) (.splitU 32 53 (.leaf2 81109158 82770695) (.splitV 98 135 (.leaf2 81648541 82979813) (.leaf2 81648541 82770695)))) (.splitV 143 200 (.splitU 55 87 (.splitV 88 125 (.splitU 5 8 (.leaf2 82114563 83220158) (.leaf2 82316913 83220158)) (.leaf2 82114563 83128759)) (.splitV 88 125 (.splitU 101 158 (.leaf2 82504362 83220158) (.leaf2 82668974 83220158)) (.splitU 101 158 (.leaf2 82504362 83128759) (.leaf2 82668974 83128759)))) (.splitU 55 87 (.splitV 98 135 (.leaf2 82114563 82979813) (.leaf2 82114563 82770695)) (.splitV 98 135 (.splitU 101 158 (.leaf2 82504362 82979813) (.leaf2 82668974 82979813)) (.leaf2 82504362 82770695))))))) (.splitU 102 173 (.splitV 121 155 (.splitU 87 155 (.leaf1 139799747 144021537 103839652 111869026) (.splitV 151 199 (.leaf1 135543590 139799747 107932154 111869026) (.leaf1 135543590 139799747 103839652 107932154))) (.leaf1 135543590 144021537 94957531 103839652)) (.splitV 121 155 (.splitU 55 89 (.splitV 151 199 (.splitU 32 53 (.leaf1 133392168 135543590 107932154 111869026) (.leaf2 81648541 82156276)) (.leaf1 131219772 135543590 103839652 107932154)) (.splitV 151 199 (.splitU 55 87 (.splitV 86 115 (.leaf2 82114563 82496684) (.leaf1 129026688 131219772 107932154 109918975)) (.splitV 86 115 (.leaf2 82504362 82496684) (.leaf2 82504362 82156276))) (.leaf1 126817539 131219772 103839652 107932154))) (.leaf1 126817539 135543590 94957531 103839652))))) (.splitU 105 197 (.splitU 91 191 (.splitV 114 125 (.leaf1 152447550 161001049 72291550 94957531) (.splitU 82 183 (.leaf1 156708697 161001049 7516318 72291550) (.leaf1 152447550 156708697 7516318 72291550))) (.splitV 114 125 (.leaf1 144021537 152447550 72291550 94957531) (.splitU 54 107 (.splitV 173 181 (.leaf1 148236101 152447550 55054762 72291550) (.leaf1 148236101 152447550 7516318 55054762)) (.splitV 173 181 (.leaf1 144021537 148236101 55054762 72291550) (.leaf1 144021537 148236101 7516318 55054762))))) (.splitU 102 173 (.splitV 114 125 (.leaf1 135543590 144021537 72291550 94957531) (.splitU 87 155 (.splitV 173 181 (.leaf1 139799747 144021537 55054762 72291550) (.leaf1 139799747 144021537 7516318 55054762)) (.splitV 173 181 (.leaf1 135543590 139799747 55054762 72291550) (.leaf1 135543590 139799747 7516318 55054762)))) (.splitV 114 125 (.leaf1 126817539 135543590 72291550 94957531) (.splitU 55 89 (.splitV 173 181 (.leaf1 131219772 135543590 55054762 72291550) (.leaf1 131219772 135543590 7516318 55054762)) (.splitV 173 181 (.leaf1 126817539 131219772 55054762 72291550) (.leaf1 126817539 131219772 7516318 55054762))))))) (.splitV 108 131 (.splitU 151 184 (.splitV 14 19 (.splitU 11 15 (.splitV 70 101 (.splitU 129 187 (.splitV 100 149 (.splitU 133 199 (.splitU 94 143 (.splitV 68 103 (.splitU 88 135 (.splitV 55 84 (.leaf2 82814809 82868802) (.leaf2 82814809 82961567)) (.splitV 55 84 (.splitV 118 181 (.leaf2 82914090 82868802) (.leaf2 82914090 82915472)) (.splitU 127 194 (.leaf2 82914090 82961567) (.leaf2 82959634 82961567)))) (.splitU 88 135 (.splitV 133 200 (.leaf2 82814809 83040935) (.leaf2 82814809 83100993)) (.splitV 133 200 (.leaf2 82914090 83040935) (.splitV 133 199 (.leaf2 82914090 83100993) (.leaf2 82914090 83137069))))) (.splitV 68 103 (.splitV 55 84 .skip (.splitU 116 175 (.splitU 101 153 (.leaf2 83000783 82961567) (.leaf2 83040077 82961567)) .skip)) (.splitU 116 175 (.splitV 133 200 (.splitU 101 153 (.leaf2 83000783 83040935) (.leaf2 83040077 83040935)) (.splitV 133 199 (.leaf2 83000783 83100993) (.leaf2 83000783 83137069))) (.splitV 133 200 (.leaf2 83075399 83040935) (.splitV 133 199 (.leaf2 83075399 83100993) (.leaf2 83075399 83137069)))))) (.splitV 68 103 .skip (.splitU 91 134 (.splitV 133 200 .skip (.splitU 95 141 (.splitV 133 199 .skip (.leaf2 83137069 83137069)) .skip)) .skip))) (.splitU 133 199 (.splitU 94 143 (.splitV 103 151 (.splitU 88 135 (.leaf2 82814809 83163669) (.splitV 113 167 (.leaf2 82914090 83163669) (.leaf2 82914090 83206259))) (.splitU 88 135 (.leaf2 82814809 83235651) (.leaf2 82914090 83235651))) (.splitV 103 151 (.splitU 116 175 (.splitV 113 167 (.leaf2 83000783 83163669) (.leaf2 83000783 83206259)) (.splitV 113 167 (.leaf2 83075399 83163669) (.leaf2 83075399 83206259))) (.splitU 116 175 (.leaf2 83000783 83235651) (.leaf2 83075399 83235651)))) (.splitV 103 151 (.splitU 91 134 (.splitV 113 167 (.splitU 95 141 (.leaf2 83137069 83163669) (.leaf2 83185537 83163669)) (.splitU 95 141 (.leaf2 83137069 83206259) (.leaf2 83185537 83206259))) (.splitV 113 167 .skip (.leaf2 83221067 83206259))) (.splitU 91 134 (.splitU 95 141 (.leaf2 83137069 83235651) (.leaf2 83185537 83235651)) (.leaf2 83221067 83235651))))) (.splitV 100 149 .skip (.splitU 37 52 (.splitV 103 151 .skip (.splitU 103 147 (.leaf2 83236534 83235651) .skip)) .skip))) (.splitU 129 187 (.splitU 133 199 (.splitV 143 200 (.splitU 94 143 (.splitV 88 125 (.splitU 88 135 (.leaf2 82814809 83220158) (.leaf2 82914090 83220158)) (.splitU 88 135 (.leaf2 82814809 83128759) (.leaf2 82914090 83128759))) (.splitV 88 125 (.splitU 116 175 (.leaf2 83000783 83220158) (.leaf2 83075399 83220158)) (.splitU 116 175 (.leaf2 83000783 83128759) (.leaf2 83075399 83128759)))) (.splitU 94 143 (.splitV 98 135 (.leaf2 82814809 82979813) (.leaf2 82814809 82770695)) (.splitV 98 135 (.splitU 116 175 (.leaf2 83000783 82979813) (.leaf2 83075399 82979813)) (.leaf2 83000783 82770695)))) (.splitV 143 200 (.splitU 91 134 (.splitV 88 125 (.splitU 95 141 (.leaf2 83137069 83220158) (.leaf2 83185537 83220158)) (.splitU 95 141 (.splitV 127 179 (.leaf2 83137069 83181685) (.leaf2 83137069 83128759)) (.splitV 127 179 (.leaf2 83185537 83181685) (.leaf2 83185537 83128759)))) (.splitV 88 125 (.splitU 128 187 (.leaf2 83221067 83220158) (.leaf2 83244335 83220158)) (.splitU 128 187 (.splitV 127 179 (.leaf2 83221067 83181685) (.leaf2 83221067 83128759)) (.splitV 127 179 (.leaf2 83244335 83181685) (.leaf2 83244335 83128759))))) (.splitU 91 134 (.splitV 98 135 (.splitU 95 141 (.leaf2 83137069 82979813) (.leaf2 83185537 82979813)) (.leaf2 83137069 82770695)) (.splitV 98 135 (.splitU 128 187 (.splitV 67 93 (.leaf2 83221067 83062124) (.leaf2 83221067 82979813)) (.splitV 67 93 (.leaf2 83244335 83062124) (.leaf2 83244335 82979813))) (.splitU 128 187 (.leaf2 83221067 82770695) (.leaf2 83244335 82770695)))))) (.splitV 143 200 (.splitU 37 52 (.splitV 88 125 (.splitU 103 147 (.splitV 95 136 (.leaf2 83236534 83244420) (.leaf2 83236534 83220158)) (.splitV 95 136 .skip (.splitU 137 194 (.leaf2 83206568 83220158) .skip))) (.splitU 103 147 (.splitU 73 105 (.splitV 127 179 (.leaf2 83252380 83181685) (.leaf2 83252380 83128759)) (.splitV 127 179 (.leaf2 83236534 83181685) (.leaf2 83236534 83128759))) (.splitV 127 179 (.splitU 137 194 (.leaf2 83206568 83181685) (.leaf2 83163749 83181685)) (.splitU 137 194 (.leaf2 83206568 83128759) (.leaf2 83163749 83128759))))) (.splitV 88 125 .skip (.splitU 138 191 (.splitV 127 179 .skip (.splitU 38 53 (.leaf2 83106121 83128759) .skip)) .skip))) (.splitU 37 52 (.splitU 103 147 (.splitV 98 135 (.splitU 73 105 (.splitV 67 93 (.leaf2 83252380 83062124) (.leaf2 83252380 82979813)) (.splitV 67 93 (.leaf2 83236534 83062124) (.leaf2 83236534 82979813))) (.splitU 73 105 (.leaf2 83252380 82770695) (.leaf2 83236534 82770695))) (.splitV 98 135 (.splitU 137 194 (.splitV 67 93 (.leaf2 83206568 83062124) (.leaf2 83206568 82979813)) (.splitV 67 93 (.leaf2 83163749 83062124) (.leaf2 83163749 82979813))) (.splitU 137 194 (.splitV 49 67 (.leaf2 83206568 82883730) (.leaf2 83206568 82770695)) (.splitV 49 67 (.leaf2 83163749 82883730) (.leaf2 83163749 82770695))))) (.splitU 138 191 (.splitV 98 135 (.splitU 38 53 (.splitV 67 93 (.leaf2 83106121 83062124) (.leaf2 83106121 82979813)) (.splitV 67 93 (.leaf2 83032704 83062124) (.leaf2 83032704 82979813))) (.splitU 38 53 (.splitV 49 67 (.leaf2 83106121 82883730) (.leaf2 83106121 82770695)) (.splitV 49 67 (.leaf2 83032704 82883730) (.leaf2 83032704 82770695)))) (.splitV 98 135 (.splitV 67 93 .skip (.splitU 99 136 (.leaf2 82945821 82979813) .skip)) (.splitV 49 67 (.splitU 99 136 (.leaf2 82945821 82883730) (.leaf2 82844645 82883730)) (.splitU 99 136 (.leaf2 82945821 82770695) (.leaf2 82844645 82770695))))))))) (.splitV 70 101 .skip (.splitU 108 139 (.splitV 143 200 .skip (.splitU 145 192 (.splitV 98 135 .skip (.splitU 131 176 (.splitV 49 67 .skip (.splitU 99 134 (.leaf2 82726472 82770695) .skip)) .skip)) .skip)) .skip))) (.splitU 11 15 (.splitU 129 187 (.splitV 121 155 (.splitU 133 199 (.splitV 151 199 (.splitU 94 143 (.splitV 86 115 (.leaf2 82814809 82496684) (.leaf2 82814809 82156276)) (.splitV 86 115 (.leaf2 83000783 82496684) (.leaf2 83000783 82156276))) (.splitU 94 143 (.leaf1 125082330 126817539 103839652 107932154) (.leaf1 123329234 125082330 103839652 107932154))) (.splitV 151 199 (.splitU 91 134 (.splitV 86 115 (.leaf2 83137069 82496684) (.leaf2 83137069 82156276)) (.splitV 86 115 (.leaf2 83221067 82496684) (.leaf2 83221067 82156276))) (.splitU 91 134 (.splitV 117 152 (.leaf1 121594299 123329234 105906454 107932154) (.leaf1 121594299 123329234 103839652 105906454)) (.splitV 117 152 (.leaf2 83221067 81746543) (.leaf1 119842668 121594299 103839652 105906454))))) (.splitU 133 199 (.leaf1 123329234 126817539 94957531 103839652) (.leaf1 119842668 123329234 94957531 103839652))) (.splitV 121 155 (.splitU 37 52 (.splitV 151 199 (.splitU 103 147 (.splitV 86 115 (.leaf2 83236534 82496684) (.leaf2 83236534 82156276)) (.splitV 86 115 (.splitU 137 194 (.leaf2 83206568 82496684) (.leaf2 83163749 82496684)) (.leaf2 83163749 82156276))) (.splitU 103 147 (.splitV 117 152 (.leaf2 83236534 81746543) (.leaf1 118050257 119842668 103839652 105906454)) (.splitV 117 152 (.leaf2 83163749 81746543) (.leaf1 116228932 118050257 103839652 105906454)))) (.splitV 151 199 (.splitU 138 191 (.splitV 86 115 (.splitU 38 53 (.splitV 121 163 (.leaf2 83106121 82641921) (.leaf2 83106121 82496684)) (.splitV 121 163 (.leaf2 83032704 82641921) (.leaf2 83032704 82496684))) (.splitU 38 53 (.leaf2 83106121 82156276) (.leaf2 83032704 82156276))) (.splitV 86 115 (.splitU 99 136 (.splitV 121 163 (.leaf2 82945821 82641921) (.leaf2 82945821 82496684)) (.splitV 121 163 (.leaf2 82844645 82641921) (.leaf2 82844645 82496684))) (.splitU 99 136 (.leaf2 82945821 82156276) (.leaf2 82844645 82156276)))) (.splitU 138 191 (.splitV 117 152 (.leaf2 83032704 81746543) (.leaf1 114359057 116228932 103839652 105906454)) (.splitV 117 152 (.leaf2 82844645 81746543) (.leaf1 112484175 114359057 103839652 105906454))))) (.splitU 37 52 (.splitV 126 157 (.leaf1 116228932 119842668 99526150 103839652) (.leaf1 116228932 119842668 94957531 99526150)) (.splitV 126 157 (.leaf1 112484175 116228932 99526150 103839652) (.leaf1 112484175 116228932 94957531 99526150))))) (.splitU 108 139 (.splitV 121 155 (.splitU 145 192 (.splitV 151 199 (.splitU 131 176 (.splitV 86 115 (.splitU 99 134 (.leaf2 82726472 82496684) (.leaf2 82591310 82496684)) (.splitU 99 134 (.leaf2 82726472 82156276) (.leaf2 82591310 82156276))) (.splitV 86 115 (.splitV 121 163 .skip (.leaf2 82275117 82496684)) (.splitV 113 150 (.leaf2 82275117 82334313) (.leaf1 108586284 110545895 107932154 108926537)))) (.splitU 131 176 (.splitV 117 152 (.leaf1 110545895 112484175 105906454 107932154) (.leaf1 110545895 112484175 103839652 105906454)) (.leaf1 108586284 110545895 103839652 107932154))) (.splitV 151 199 (.splitV 86 115 .skip (.leaf1 104539974 108586284 107932154 109918975)) (.leaf1 104539974 108586284 103839652 107932154))) (.splitU 145 192 (.leaf1 108586284 112484175 94957531 103839652) (.leaf1 104539974 108586284 94957531 103839652))) (.splitV 121 155 (.splitV 151 199 .skip (.leaf1 95766910 104539974 103839652 107932154)) (.leaf1 95766910 104539974 94957531 103839652))))) (.splitV 14 19 .skip (.splitU 128 141 (.splitV 121 155 .skip (.splitU 70 81 (.leaf1 85762276 95766910 94957531 103839652) .skip)) .skip))) (.splitU 151 184 (.splitU 11 15 (.splitV 114 125 (.splitU 129 187 (.splitV 112 129 (.leaf1 119842668 126817539 84751135 94957531) (.leaf1 119842668 126817539 72291550 84751135)) (.splitV 112 129 (.leaf1 112484175 119842668 84751135 94957531) (.leaf1 112484175 119842668 72291550 84751135))) (.splitU 129 187 (.splitV 173 181 (.leaf1 119842668 126817539 55054762 72291550) (.leaf1 119842668 126817539 7516318 55054762)) (.splitV 173 181 (.leaf1 112484175 119842668 55054762 72291550) (.leaf1 112484175 119842668 7516318 55054762)))) (.splitV 114 125 (.splitU 108 139 (.splitV 112 129 (.leaf1 104539974 112484175 84751135 94957531) (.leaf1 104539974 112484175 72291550 84751135)) (.splitV 112 129 (.leaf1 95766910 104539974 84751135 94957531) (.leaf1 95766910 104539974 72291550 84751135))) (.splitU 108 139 (.splitV 173 181 (.leaf1 104539974 112484175 55054762 72291550) (.leaf1 104539974 112484175 7516318 55054762)) (.splitV 173 181 (.leaf1 95766910 104539974 55054762 72291550) (.splitU 135 169 (.leaf1 100277846 104539974 7516318 55054762) (.leaf1 95766910 100277846 7516318 55054762)))))) (.splitV 114 125 (.splitU 128 141 (.splitV 112 129 (.splitU 70 81 (.leaf1 85762276 95766910 84751135 94957531) (.leaf1 73629917 85762276 84751135 94957531)) (.splitU 70 81 (.leaf1 85762276 95766910 72291550 84751135) (.leaf1 73629917 85762276 72291550 84751135))) (.splitV 112 129 .skip (.splitU 137 144 (.leaf1 57178783 73629917 72291550 84751135) .skip))) (.splitU 128 141 (.splitU 70 81 (.splitV 173 181 (.leaf1 85762276 95766910 55054762 72291550) (.splitU 139 165 (.splitV 175 179 (.leaf1 90960405 95766910 41853437 55054762) (.leaf1 90960405 95766910 7516318 41853437)) (.splitV 175 179 (.leaf1 85762276 90960405 41853437 55054762) (.leaf1 85762276 90960405 7516318 41853437)))) (.splitV 173 181 (.leaf1 73629917 85762276 55054762 72291550) (.splitU 171 193 (.splitV 175 179 (.leaf1 80041973 85762276 41853437 55054762) (.leaf1 80041973 85762276 7516318 41853437)) (.splitV 175 179 (.leaf1 73629917 80041973 41853437 55054762) (.leaf1 73629917 80041973 7516318 41853437))))) (.splitU 137 144 (.splitV 173 181 (.leaf1 57178783 73629917 55054762 72291550) (.splitU 66 71 (.splitV 175 179 (.leaf1 66215194 73629917 41853437 55054762) (.leaf1 66215194 73629917 7516318 41853437)) (.splitV 175 179 (.leaf1 57178783 66215194 41853437 55054762) (.splitU 79 84 (.leaf1 61959621 66215194 7516318 41853437) (.splitV 87 88 (.leaf1 57178783 61959621 31721866 41853437) (.leaf1 57178783 61959621 7516318 31721866)))))) (.splitV 173 181 (.splitV 113 121 .skip (.splitU 109 112 (.leaf1 45038802 57178783 55054762 64586134) .skip)) (.splitU 109 112 (.splitV 175 179 (.leaf1 45038802 57178783 41853437 55054762) (.splitU 51 53 (.splitV 87 88 (.leaf1 51688559 57178783 31721866 41853437) (.leaf1 51688559 57178783 7516318 31721866)) (.splitV 87 88 (.leaf1 45038802 51688559 31721866 41853437) (.leaf1 45038802 51688559 7516318 31721866)))) (.splitV 175 179 (.leaf1 22498785 45038802 41853437 55054762) (.splitV 87 88 (.leaf1 22498785 45038802 31721866 41853437) (.splitU 62 63 (.splitU 46 47 (.leaf1 41027799 45038802 7516318 31721866) (.leaf1 36403311 41027799 7516318 31721866)) (.splitV 169 170 (.leaf1 22498785 36403311 24096154 31721866) (.splitU 95 96 (.leaf1 30598572 36403311 7516318 24096154) (.leaf1 22498785 30598572 7516318 24096154)))))))))))))))))))))

private theorem boxCert_ok :
    checkBox boxCert 1 1000 199 200 1 1000 9996 10000 = true := by decide

set_option maxHeartbeats 800000 in
lemma boxOkCommon_sound {u0p u0q u1p u1q v0p v0q v1p v1q ra0 ra1 rb0 rb1 : ℕ}
    (hu0p : 0 < u0p) (hu01 : u0p * u1q < u1p * u0q) (hu1q : u1p < u1q)
    (hv0p : 0 < v0p) (hv01 : v0p * v1q < v1p * v0q) (hv1q : v1p < v1q)
    (hok : boxOkCommon u0p u0q u1p u1q v0p v0q v1p v1q ra0 ra1 rb0 rb1 = true)
    {u v : ℝ}
    (hu0 : (u0p : ℝ) / (u0q : ℝ) ≤ u) (hu1 : u ≤ (u1p : ℝ) / (u1q : ℝ))
    (hv0 : (v0p : ℝ) / (v0q : ℝ) ≤ v) (hv1 : v ≤ (v1p : ℝ) / (v1q : ℝ))
    (hRu : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      -Real.log u = (1 - t) * (-Real.log ((u1p : ℝ) / (u1q : ℝ))) + t * (-Real.log ((u0p : ℝ) / (u0q : ℝ))) →
      ((1 - t) * (ra0 : ℝ) + t * (ra1 : ℝ)) / (S : ℝ) ≤ Real.sqrt (binEnt (Kcub u u)) / u)
    (hRv : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      -Real.log v = (1 - s) * (-Real.log ((v1p : ℝ) / (v1q : ℝ))) + s * (-Real.log ((v0p : ℝ) / (v0q : ℝ))) →
      ((1 - s) * (rb0 : ℝ) + s * (rb1 : ℝ)) / (S : ℝ) ≤ Real.sqrt (binEnt (Kcub v v)) / v) :
    (16201 / 20000) * (v * binEnt u + u * binEnt v) ≤
      (41 / 50) * binEnt (u * v) + (9 / 50) * Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) := by
  have hu1p : 0 < u1p := by
    by_contra h; simp only [not_lt, Nat.le_zero] at h; subst h; simp at hu01
  have hu0q : 0 < u0q := by
    by_contra h; simp only [not_lt, Nat.le_zero] at h; subst h; simp at hu01
  have hu0_lt : u0p < u0q := by nlinarith
  have hv1p : 0 < v1p := by
    by_contra h; simp only [not_lt, Nat.le_zero] at h; subst h; simp at hv01
  have hv0q : 0 < v0q := by
    by_contra h; simp only [not_lt, Nat.le_zero] at h; subst h; simp at hv01
  have hv0_lt : v0p < v0q := by nlinarith
  have hu1q_pos : 0 < u1q := lt_trans hu1p hu1q
  have hv1q_pos : 0 < v1q := lt_trans hv1p hv1q
  set ump := u0p * u1q + u1p * u0q
  set umq := 2 * u0q * u1q
  set vmp := v0p * v1q + v1p * v0q
  set vmq := 2 * v0q * v1q
  have hump_pos : 0 < ump := by positivity
  have hump_lt : ump < umq := by dsimp [ump, umq]; nlinarith only [hu0_lt, hu1q]
  have humq_pos : 0 < umq := lt_trans hump_pos hump_lt
  have hvmp_pos : 0 < vmp := by positivity
  have hvmp_lt : vmp < vmq := by dsimp [vmp, vmq]; nlinarith only [hv0_lt, hv1q]
  have hvmq_pos : 0 < vmq := lt_trans hvmp_pos hvmp_lt
  unfold boxOkCommon at hok
  dsimp only at hok
  cases h_gs0 : gNat (u1p * v1p) (u1q * v1q) with | none => rw [h_gs0] at hok; simp at hok | some v_gs0 =>
  rcases v_gs0 with ⟨gs0Lo, _⟩; rw [h_gs0] at hok
  cases h_gs1 : gNat (u0p * v0p) (u0q * v0q) with | none => rw [h_gs1] at hok; simp at hok | some v_gs1 =>
  rcases v_gs1 with ⟨gs1Lo, _⟩; rw [h_gs1] at hok
  cases h_wa : logPosNat (u1p * u0q) (u1q * u0p) with | none => rw [h_wa] at hok; simp at hok | some v_wa =>
  rcases v_wa with ⟨waLo, waHi⟩; rw [h_wa] at hok
  cases h_wb : logPosNat (v1p * v0q) (v1q * v0p) with | none => rw [h_wb] at hok; simp at hok | some v_wb =>
  rcases v_wb with ⟨wbLo, wbHi⟩; rw [h_wb] at hok
  cases h_gam : gNat ump umq with | none => rw [h_gam] at hok; simp at hok | some v_gam =>
  rcases v_gam with ⟨_, gamHi⟩; rw [h_gam] at hok
  cases h_gpam : gpNat ump umq with | none => rw [h_gpam] at hok; simp at hok | some v_gpam =>
  rcases v_gpam with ⟨gpamLo, gpamHi⟩; rw [h_gpam] at hok
  cases h_gbm : gNat vmp vmq with | none => rw [h_gbm] at hok; simp at hok | some v_gbm =>
  rcases v_gbm with ⟨_, gbmHi⟩; rw [h_gbm] at hok
  cases h_gpbm : gpNat vmp vmq with | none => rw [h_gpbm] at hok; simp at hok | some v_gpbm =>
  rcases v_gpbm with ⟨gpbmLo, gpbmHi⟩; rw [h_gpbm] at hok
  cases h_d1a : logPosNat (u1p * umq) (u1q * ump) with | none => rw [h_d1a] at hok; simp at hok | some v_d1a =>
  rcases v_d1a with ⟨d1aLo, _⟩; rw [h_d1a] at hok
  cases h_d0a : logPosNat (ump * u0q) (umq * u0p) with | none => rw [h_d0a] at hok; simp at hok | some v_d0a =>
  rcases v_d0a with ⟨_, d0aHi⟩; rw [h_d0a] at hok
  cases h_d1b : logPosNat (v1p * vmq) (v1q * vmp) with | none => rw [h_d1b] at hok; simp at hok | some v_d1b =>
  rcases v_d1b with ⟨d1bLo, _⟩; rw [h_d1b] at hok
  cases h_d0b : logPosNat (vmp * v0q) (vmq * v0p) with | none => rw [h_d0b] at hok; simp at hok | some v_d0b =>
  rcases v_d0b with ⟨_, d0bHi⟩; rw [h_d0b] at hok
  dsimp only at hok
  obtain ⟨hsubA, hsubB, hc00, hc11, hc01, hc10⟩ := of_decide_eq_true hok
  set subA := (gpamLo * d1aLo) / S
  set subB := (gpbmLo * d1bLo) / S
  set gta0Hi := gamHi - subA
  set gta1Hi := gamHi + cnat (gpamHi * d0aHi) S
  set gtb0Hi := gbmHi - subB
  set gtb1Hi := gbmHi + cnat (gpbmHi * d0bHi) S
  set gs01 := if gs1Lo ≥ gs0Lo && waHi + wbLo > 0 then
                gs0Lo + ((gs1Lo - gs0Lo) * wbLo) / (waHi + wbLo) else gs1Lo
  set gs10 := if gs1Lo ≥ gs0Lo && waLo + wbHi > 0 then
                gs0Lo + ((gs1Lo - gs0Lo) * waLo) / (waLo + wbHi) else gs1Lo
  -- Coordinates a0 < a1, b0 < b1
  have hu0qR : (0 : ℝ) < (u0q : ℝ) := Nat.cast_pos.mpr hu0q
  have hu1qR : (0 : ℝ) < (u1q : ℝ) := Nat.cast_pos.mpr (lt_trans hu1p hu1q)
  have hv0qR : (0 : ℝ) < (v0q : ℝ) := Nat.cast_pos.mpr hv0q
  have hv1qR : (0 : ℝ) < (v1q : ℝ) := Nat.cast_pos.mpr (lt_trans hv1p hv1q)
  have hu0_pos : (0 : ℝ) < (u0p : ℝ) / (u0q : ℝ) := div_pos (Nat.cast_pos.mpr hu0p) hu0qR
  have hu1_pos : (0 : ℝ) < (u1p : ℝ) / (u1q : ℝ) := div_pos (Nat.cast_pos.mpr hu1p) hu1qR
  have hu1_lt1 : (u1p : ℝ) / (u1q : ℝ) < 1 := (div_lt_one hu1qR).mpr (Nat.cast_lt.mpr hu1q)
  have hu01R : (u0p : ℝ) / (u0q : ℝ) < (u1p : ℝ) / (u1q : ℝ) := by
    rw [div_lt_div_iff₀ hu0qR hu1qR]; exact_mod_cast hu01
  have hv0_pos : (0 : ℝ) < (v0p : ℝ) / (v0q : ℝ) := div_pos (Nat.cast_pos.mpr hv0p) hv0qR
  have hv1_pos : (0 : ℝ) < (v1p : ℝ) / (v1q : ℝ) := div_pos (Nat.cast_pos.mpr hv1p) hv1qR
  have hv1_lt1 : (v1p : ℝ) / (v1q : ℝ) < 1 := (div_lt_one hv1qR).mpr (Nat.cast_lt.mpr hv1q)
  have hv01R : (v0p : ℝ) / (v0q : ℝ) < (v1p : ℝ) / (v1q : ℝ) := by
    rw [div_lt_div_iff₀ hv0qR hv1qR]; exact_mod_cast hv01
  have hu_pos : 0 < u := lt_of_lt_of_le hu0_pos hu0
  have hu_lt1 : u < 1 := lt_of_le_of_lt hu1 hu1_lt1
  have hv_pos : 0 < v := lt_of_lt_of_le hv0_pos hv0
  have hv_lt1 : v < 1 := lt_of_le_of_lt hv1 hv1_lt1
  let a0 := -Real.log ((u1p : ℝ) / (u1q : ℝ))
  let a1 := -Real.log ((u0p : ℝ) / (u0q : ℝ))
  let a := -Real.log u
  let b0 := -Real.log ((v1p : ℝ) / (v1q : ℝ))
  let b1 := -Real.log ((v0p : ℝ) / (v0q : ℝ))
  let b := -Real.log v
  have ha0_pos : 0 < a0 := by dsimp [a0]; linarith [Real.log_neg hu1_pos hu1_lt1]
  have hb0_pos : 0 < b0 := by dsimp [b0]; linarith [Real.log_neg hv1_pos hv1_lt1]
  have ha01 : a0 < a1 := by dsimp [a0, a1]; linarith [Real.log_lt_log hu0_pos hu01R]
  have hb01 : b0 < b1 := by dsimp [b0, b1]; linarith [Real.log_lt_log hv0_pos hv01R]
  have ha_lo : a0 ≤ a := by dsimp [a0, a]; linarith [Real.log_le_log hu_pos hu1]
  have ha_hi : a ≤ a1 := by dsimp [a, a1]; linarith [Real.log_le_log hu0_pos hu0]
  have hb_lo : b0 ≤ b := by dsimp [b0, b]; linarith [Real.log_le_log hv_pos hv1]
  have hb_hi : b ≤ b1 := by dsimp [b, b1]; linarith [Real.log_le_log hv0_pos hv0]
  let da := a1 - a0
  let db := b1 - b0
  have hda : 0 < da := sub_pos.mpr ha01
  have hdb : 0 < db := sub_pos.mpr hb01
  let t := (a - a0) / da
  let s := (b - b0) / db
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hda)
  have ht1 : t ≤ 1 := (div_le_one hda).mpr (by dsimp [da]; linarith)
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (le_of_lt hdb)
  have hs1 : s ≤ 1 := (div_le_one hdb).mpr (by dsimp [db]; linarith)
  have ha_eq : a = (1 - t) * a0 + t * a1 := by
    have hda' : a1 - a0 ≠ 0 := ne_of_gt hda
    dsimp [t, da]; field_simp [hda']; ring
  have hb_eq : b = (1 - s) * b0 + s * b1 := by
    have hdb' : b1 - b0 ≠ 0 := ne_of_gt hdb
    dsimp [s, db]; field_simp [hdb']; ring
  -- Interval soundness for da, db
  have hu0pR : (0 : ℝ) < (u0p : ℝ) := Nat.cast_pos.mpr hu0p
  have hu1pR : (0 : ℝ) < (u1p : ℝ) := Nat.cast_pos.mpr hu1p
  have hv0pR : (0 : ℝ) < (v0p : ℝ) := Nat.cast_pos.mpr hv0p
  have hv1pR : (0 : ℝ) < (v1p : ℝ) := Nat.cast_pos.mpr hv1p
  have humpR : (0 : ℝ) < (ump : ℝ) := Nat.cast_pos.mpr hump_pos
  have humqR : (0 : ℝ) < (umq : ℝ) := Nat.cast_pos.mpr humq_pos
  have hvmpR : (0 : ℝ) < (vmp : ℝ) := Nat.cast_pos.mpr hvmp_pos
  have hvmqR : (0 : ℝ) < (vmq : ℝ) := Nat.cast_pos.mpr hvmq_pos
  have hda_eq : da = Real.log (((u1p * u0q : ℕ) : ℝ) / ((u1q * u0p : ℕ) : ℝ)) := by
    dsimp [da, a0, a1]
    rw [Real.log_div (ne_of_gt hu1pR) (ne_of_gt hu1qR),
      Real.log_div (ne_of_gt hu0pR) (ne_of_gt hu0qR)]
    push_cast
    rw [Real.log_div (ne_of_gt (mul_pos hu1pR hu0qR)) (ne_of_gt (mul_pos hu1qR hu0pR)),
      Real.log_mul (ne_of_gt hu1pR) (ne_of_gt hu0qR),
      Real.log_mul (ne_of_gt hu1qR) (ne_of_gt hu0pR)]
    ring
  have hdb_eq : db = Real.log (((v1p * v0q : ℕ) : ℝ) / ((v1q * v0p : ℕ) : ℝ)) := by
    dsimp [db, b0, b1]
    rw [Real.log_div (ne_of_gt hv1pR) (ne_of_gt hv1qR),
      Real.log_div (ne_of_gt hv0pR) (ne_of_gt hv0qR)]
    push_cast
    rw [Real.log_div (ne_of_gt (mul_pos hv1pR hv0qR)) (ne_of_gt (mul_pos hv1qR hv0pR)),
      Real.log_mul (ne_of_gt hv1pR) (ne_of_gt hv0qR),
      Real.log_mul (ne_of_gt hv1qR) (ne_of_gt hv0pR)]
    ring
  obtain ⟨hwaLo, hwaHi⟩ := logPosNat_sound (Nat.mul_pos hu1q_pos hu0p) (by nlinarith only [hu01]) h_wa
  obtain ⟨hwbLo, hwbHi⟩ := logPosNat_sound (Nat.mul_pos hv1q_pos hv0p) (by nlinarith only [hv01]) h_wb
  rw [← hda_eq] at hwaLo hwaHi
  rw [← hdb_eq] at hwbLo hwbHi
  have hwaHi_pos : 0 < waHi := by
    have : (0 : ℝ) < (waHi : ℝ) := (div_pos_iff_of_pos_right S_pos).mp (lt_of_lt_of_le hda hwaHi)
    exact_mod_cast this
  have hwbHi_pos : 0 < wbHi := by
    have : (0 : ℝ) < (wbHi : ℝ) := (div_pos_iff_of_pos_right S_pos).mp (lt_of_lt_of_le hdb hwbHi)
    exact_mod_cast this
  -- Tangent upper bounds on gFun a and gFun b
  let am := Real.log ((umq : ℝ) / (ump : ℝ))
  let bm := Real.log ((vmq : ℝ) / (vmp : ℝ))
  have ham_pos : 0 < am := Real.log_pos ((one_lt_div humpR).mpr (Nat.cast_lt.mpr hump_lt))
  have hbm_pos : 0 < bm := Real.log_pos ((one_lt_div hvmpR).mpr (Nat.cast_lt.mpr hvmp_lt))
  have hd1a_eq : am - a0 = Real.log (((u1p * umq : ℕ) : ℝ) / ((u1q * ump : ℕ) : ℝ)) := by
    dsimp [am, a0]
    rw [Real.log_div (ne_of_gt humqR) (ne_of_gt humpR),
      Real.log_div (ne_of_gt hu1pR) (ne_of_gt hu1qR)]
    push_cast
    rw [Real.log_div (ne_of_gt (mul_pos hu1pR humqR)) (ne_of_gt (mul_pos hu1qR humpR)),
      Real.log_mul (ne_of_gt hu1pR) (ne_of_gt humqR),
      Real.log_mul (ne_of_gt hu1qR) (ne_of_gt humpR)]
    ring
  have hd0a_eq : a1 - am = Real.log (((ump * u0q : ℕ) : ℝ) / ((umq * u0p : ℕ) : ℝ)) := by
    dsimp [am, a1]
    rw [Real.log_div (ne_of_gt humqR) (ne_of_gt humpR),
      Real.log_div (ne_of_gt hu0pR) (ne_of_gt hu0qR)]
    push_cast
    rw [Real.log_div (ne_of_gt (mul_pos humpR hu0qR)) (ne_of_gt (mul_pos humqR hu0pR)),
      Real.log_mul (ne_of_gt humpR) (ne_of_gt hu0qR),
      Real.log_mul (ne_of_gt humqR) (ne_of_gt hu0pR)]
    ring
  have hd1b_eq : bm - b0 = Real.log (((v1p * vmq : ℕ) : ℝ) / ((v1q * vmp : ℕ) : ℝ)) := by
    dsimp [bm, b0]
    rw [Real.log_div (ne_of_gt hvmqR) (ne_of_gt hvmpR),
      Real.log_div (ne_of_gt hv1pR) (ne_of_gt hv1qR)]
    push_cast
    rw [Real.log_div (ne_of_gt (mul_pos hv1pR hvmqR)) (ne_of_gt (mul_pos hv1qR hvmpR)),
      Real.log_mul (ne_of_gt hv1pR) (ne_of_gt hvmqR),
      Real.log_mul (ne_of_gt hv1qR) (ne_of_gt hvmpR)]
    ring
  have hd0b_eq : b1 - bm = Real.log (((vmp * v0q : ℕ) : ℝ) / ((vmq * v0p : ℕ) : ℝ)) := by
    dsimp [bm, b1]
    rw [Real.log_div (ne_of_gt hvmqR) (ne_of_gt hvmpR),
      Real.log_div (ne_of_gt hv0pR) (ne_of_gt hv0qR)]
    push_cast
    rw [Real.log_div (ne_of_gt (mul_pos hvmpR hv0qR)) (ne_of_gt (mul_pos hvmqR hv0pR)),
      Real.log_mul (ne_of_gt hvmpR) (ne_of_gt hv0qR),
      Real.log_mul (ne_of_gt hvmqR) (ne_of_gt hv0pR)]
    ring
  have hu1_um : u1q * ump ≤ u1p * umq := by dsimp [ump, umq]; nlinarith only [hu01]
  have hum_u0 : umq * u0p ≤ ump * u0q := by dsimp [ump, umq]; nlinarith only [hu01]
  have hv1_vm : v1q * vmp ≤ v1p * vmq := by dsimp [vmp, vmq]; nlinarith only [hv01]
  have hvm_v0 : vmq * v0p ≤ vmp * v0q := by dsimp [vmp, vmq]; nlinarith only [hv01]
  obtain ⟨_, hgamHi⟩ := gNat_sound hump_pos hump_lt h_gam
  obtain ⟨hgpamLo, hgpamHi⟩ := gpNat_sound hump_pos hump_lt h_gpam
  obtain ⟨_, hgbmHi⟩ := gNat_sound hvmp_pos hvmp_lt h_gbm
  obtain ⟨hgpbmLo, hgpbmHi⟩ := gpNat_sound hvmp_pos hvmp_lt h_gpbm
  obtain ⟨hd1aLo, _⟩ := logPosNat_sound (Nat.mul_pos hu1q_pos hump_pos) hu1_um h_d1a
  obtain ⟨_, hd0aHi⟩ := logPosNat_sound (Nat.mul_pos humq_pos hu0p) hum_u0 h_d0a
  obtain ⟨hd1bLo, _⟩ := logPosNat_sound (Nat.mul_pos hv1q_pos hvmp_pos) hv1_vm h_d1b
  obtain ⟨_, hd0bHi⟩ := logPosNat_sound (Nat.mul_pos hvmq_pos hv0p) hvm_v0 h_d0b
  rw [← hd1a_eq] at hd1aLo; rw [← hd0a_eq] at hd0aHi
  rw [← hd1b_eq] at hd1bLo; rw [← hd0b_eq] at hd0bHi
  have hga_ub : gFun a ≤ ((1 - t) * (gta0Hi : ℝ) + t * (gta1Hi : ℝ)) / (S : ℝ) := by
    have htng := gFun_le_tangent (lt_of_lt_of_le ha0_pos ha_lo) ham_pos
    let gpa := -Real.exp am * Real.log (1 - Real.exp (-am))
    have hgpa0 : 0 ≤ gpa := le_of_lt (gFun_deriv_pos ham_pos)
    have h0 : gFun am + gpa * (a0 - am) ≤ (gta0Hi : ℝ) / (S : ℝ) := by
      have hmul : ((gpamLo : ℝ) / (S : ℝ)) * ((d1aLo : ℝ) / (S : ℝ)) ≤ gpa * (am - a0) :=
        mul_le_mul hgpamLo hd1aLo (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)) hgpa0
      have hdiv := natDiv_le_real (gpamLo * d1aLo) S (by unfold S; omega)
      have hsub : ((subA : ℕ) : ℝ) / (S : ℝ) ≤ ((gpamLo : ℝ) / (S : ℝ)) * ((d1aLo : ℝ) / (S : ℝ)) := by
        calc (subA : ℝ) / (S : ℝ) ≤ (((gpamLo * d1aLo : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) :=
              div_le_div_of_nonneg_right hdiv (le_of_lt S_pos)
          _ = ((gpamLo : ℝ) / (S : ℝ)) * ((d1aLo : ℝ) / (S : ℝ)) := by push_cast; ring
      have hcast : (gta0Hi : ℝ) = (gamHi : ℝ) - (subA : ℝ) := Nat.cast_sub hsubA
      rw [hcast, sub_div]
      linarith only [hgamHi, hmul, hsub]
    have h1 : gFun am + gpa * (a1 - am) ≤ (gta1Hi : ℝ) / (S : ℝ) := by
      have ha1m : 0 ≤ a1 - am := by
        rw [hd0a_eq]
        exact Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (Nat.mul_pos humq_pos hu0p))).mpr
          (Nat.cast_le.mpr hum_u0))
      have hmul : gpa * (a1 - am) ≤ ((gpamHi : ℝ) / (S : ℝ)) * ((d0aHi : ℝ) / (S : ℝ)) :=
        mul_le_mul hgpamHi hd0aHi ha1m (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos))
      have hcn := real_le_cnat (gpamHi * d0aHi) S (by unfold S; omega)
      have hup : ((gpamHi : ℝ) / (S : ℝ)) * ((d0aHi : ℝ) / (S : ℝ)) ≤ (cnat (gpamHi * d0aHi) S : ℝ) / (S : ℝ) := by
        calc ((gpamHi : ℝ) / (S : ℝ)) * ((d0aHi : ℝ) / (S : ℝ))
            = (((gpamHi * d0aHi : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
          _ ≤ (cnat (gpamHi * d0aHi) S : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcn (le_of_lt S_pos)
      dsimp [gta1Hi]; push_cast; rw [add_div]; linarith only [hgamHi, hmul, hup]
    have haff : gFun am + gpa * (a - am) =
        (1 - t) * (gFun am + gpa * (a0 - am)) + t * (gFun am + gpa * (a1 - am)) := by
      rw [ha_eq]; ring
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left h1 ht0)
    have hrhs : (1 - t) * ((gta0Hi : ℝ) / (S : ℝ)) + t * ((gta1Hi : ℝ) / (S : ℝ)) =
        ((1 - t) * (gta0Hi : ℝ) + t * (gta1Hi : ℝ)) / (S : ℝ) := by ring
    linarith only [htng, haff, hcomb, hrhs]
  have hgb_ub : gFun b ≤ ((1 - s) * (gtb0Hi : ℝ) + s * (gtb1Hi : ℝ)) / (S : ℝ) := by
    have htng := gFun_le_tangent (lt_of_lt_of_le hb0_pos hb_lo) hbm_pos
    let gpb := -Real.exp bm * Real.log (1 - Real.exp (-bm))
    have hgpb0 : 0 ≤ gpb := le_of_lt (gFun_deriv_pos hbm_pos)
    have h0 : gFun bm + gpb * (b0 - bm) ≤ (gtb0Hi : ℝ) / (S : ℝ) := by
      have hmul : ((gpbmLo : ℝ) / (S : ℝ)) * ((d1bLo : ℝ) / (S : ℝ)) ≤ gpb * (bm - b0) :=
        mul_le_mul hgpbmLo hd1bLo (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)) hgpb0
      have hdiv := natDiv_le_real (gpbmLo * d1bLo) S (by unfold S; omega)
      have hsub : ((subB : ℕ) : ℝ) / (S : ℝ) ≤ ((gpbmLo : ℝ) / (S : ℝ)) * ((d1bLo : ℝ) / (S : ℝ)) := by
        calc (subB : ℝ) / (S : ℝ) ≤ (((gpbmLo * d1bLo : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) :=
              div_le_div_of_nonneg_right hdiv (le_of_lt S_pos)
          _ = ((gpbmLo : ℝ) / (S : ℝ)) * ((d1bLo : ℝ) / (S : ℝ)) := by push_cast; ring
      have hcast : (gtb0Hi : ℝ) = (gbmHi : ℝ) - (subB : ℝ) := Nat.cast_sub hsubB
      rw [hcast, sub_div]; linarith only [hgbmHi, hmul, hsub]
    have h1 : gFun bm + gpb * (b1 - bm) ≤ (gtb1Hi : ℝ) / (S : ℝ) := by
      have hb1m : 0 ≤ b1 - bm := by
        rw [hd0b_eq]
        exact Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (Nat.mul_pos hvmq_pos hv0p))).mpr
          (Nat.cast_le.mpr hvm_v0))
      have hmul : gpb * (b1 - bm) ≤ ((gpbmHi : ℝ) / (S : ℝ)) * ((d0bHi : ℝ) / (S : ℝ)) :=
        mul_le_mul hgpbmHi hd0bHi hb1m (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos))
      have hcn := real_le_cnat (gpbmHi * d0bHi) S (by unfold S; omega)
      have hup : ((gpbmHi : ℝ) / (S : ℝ)) * ((d0bHi : ℝ) / (S : ℝ)) ≤ (cnat (gpbmHi * d0bHi) S : ℝ) / (S : ℝ) := by
        calc ((gpbmHi : ℝ) / (S : ℝ)) * ((d0bHi : ℝ) / (S : ℝ))
            = (((gpbmHi * d0bHi : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
          _ ≤ (cnat (gpbmHi * d0bHi) S : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcn (le_of_lt S_pos)
      dsimp [gtb1Hi]; push_cast; rw [add_div]; linarith only [hgbmHi, hmul, hup]
    have haff : gFun bm + gpb * (b - bm) =
        (1 - s) * (gFun bm + gpb * (b0 - bm)) + s * (gFun bm + gpb * (b1 - bm)) := by
      rw [hb_eq]; ring
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hs1))
      (mul_le_mul_of_nonneg_left h1 hs0)
    have hrhs : (1 - s) * ((gtb0Hi : ℝ) / (S : ℝ)) + s * ((gtb1Hi : ℝ) / (S : ℝ)) =
        ((1 - s) * (gtb0Hi : ℝ) + s * (gtb1Hi : ℝ)) / (S : ℝ) := by ring
    linarith only [htng, haff, hcomb, hrhs]
  -- Chord lower bound on gFun (a + b)
  have hab0_eq : a0 + b0 = Real.log (((u1q * v1q : ℕ) : ℝ) / ((u1p * v1p : ℕ) : ℝ)) := by
    dsimp [a0, b0]
    rw [Real.log_div (ne_of_gt hu1pR) (ne_of_gt hu1qR),
      Real.log_div (ne_of_gt hv1pR) (ne_of_gt hv1qR)]
    push_cast
    rw [Real.log_div (ne_of_gt (mul_pos hu1qR hv1qR)) (ne_of_gt (mul_pos hu1pR hv1pR)),
      Real.log_mul (ne_of_gt hu1qR) (ne_of_gt hv1qR),
      Real.log_mul (ne_of_gt hu1pR) (ne_of_gt hv1pR)]
    ring
  have hab1_eq : a1 + b1 = Real.log (((u0q * v0q : ℕ) : ℝ) / ((u0p * v0p : ℕ) : ℝ)) := by
    dsimp [a1, b1]
    rw [Real.log_div (ne_of_gt hu0pR) (ne_of_gt hu0qR),
      Real.log_div (ne_of_gt hv0pR) (ne_of_gt hv0qR)]
    push_cast
    rw [Real.log_div (ne_of_gt (mul_pos hu0qR hv0qR)) (ne_of_gt (mul_pos hu0pR hv0pR)),
      Real.log_mul (ne_of_gt hu0qR) (ne_of_gt hv0qR),
      Real.log_mul (ne_of_gt hu0pR) (ne_of_gt hv0pR)]
    ring
  obtain ⟨hgs0, _⟩ := gNat_sound (Nat.mul_pos hu1p hv1p) (Nat.mul_lt_mul'' hu1q hv1q) h_gs0
  obtain ⟨hgs1, _⟩ := gNat_sound (Nat.mul_pos hu0p hv0p) (Nat.mul_lt_mul'' hu0_lt hv0_lt) h_gs1
  rw [← hab0_eq] at hgs0; rw [← hab1_eq] at hgs1
  let lam := (t * da + s * db) / (da + db)
  have hlam0 : 0 ≤ lam := div_nonneg (add_nonneg (mul_nonneg ht0 (le_of_lt hda)) (mul_nonneg hs0 (le_of_lt hdb))) (by linarith only [hda, hdb])
  have hlam1 : lam ≤ 1 := (div_le_one (by linarith only [hda, hdb])).mpr (by nlinarith only [ht1, hs1, hda, hdb])
  have hab_lam : a + b = (1 - lam) * (a0 + b0) + lam * (a1 + b1) := by
    rw [ha_eq, hb_eq]; dsimp [lam, da, db]; field_simp [show a1 - a0 + (b1 - b0) ≠ 0 by linarith only [ha01, hb01]]; ring
  have hgab_chord : (1 - lam) * (gs0Lo : ℝ) + lam * (gs1Lo : ℝ) ≤ (S : ℝ) * gFun (a + b) := by
    have hc := gFun_chord (add_pos ha0_pos hb0_pos) (le_of_lt (add_lt_add ha01 hb01)) hlam0 hlam1
    rw [← hab_lam] at hc
    have h1 := add_le_add (mul_le_mul_of_nonneg_left hgs0 (sub_nonneg.mpr hlam1))
      (mul_le_mul_of_nonneg_left hgs1 hlam0)
    have h2 : ((1 - lam) * (gs0Lo : ℝ) + lam * (gs1Lo : ℝ)) / (S : ℝ) ≤ gFun (a + b) := by
      have hrew : ((1 - lam) * (gs0Lo : ℝ) + lam * (gs1Lo : ℝ)) / (S : ℝ) =
          (1 - lam) * ((gs0Lo : ℝ) / (S : ℝ)) + lam * ((gs1Lo : ℝ) / (S : ℝ)) := by ring
      linarith only [hrew, h1, hc]
    simpa [mul_comm] using (div_le_iff₀ S_pos).mp h2
  have hgs01_le : (gs01 : ℝ) ≤ (1 - db / (da + db)) * (gs0Lo : ℝ) + (db / (da + db)) * (gs1Lo : ℝ) := by
    dsimp [gs01]
    by_cases hcond : (decide (gs1Lo ≥ gs0Lo) && decide (waHi + wbLo > 0)) = true
    · rw [if_pos hcond]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hge, hpos⟩ := hcond
      have hdiv := natDiv_le_real ((gs1Lo - gs0Lo) * wbLo) (waHi + wbLo) hpos
      have hsub : ((gs1Lo - gs0Lo : ℕ) : ℝ) = (gs1Lo : ℝ) - (gs0Lo : ℝ) := Nat.cast_sub hge
      have hrat : (wbLo : ℝ) / ((waHi : ℝ) + (wbLo : ℝ)) ≤ db / (da + db) := by
        rw [div_le_div_iff₀ (by exact_mod_cast hpos) (by linarith only [hda, hdb])]
        have hwb' : (wbLo : ℝ) ≤ db * (S : ℝ) := (div_le_iff₀ S_pos).mp hwbLo
        have hwa' : da * (S : ℝ) ≤ (waHi : ℝ) := (le_div_iff₀ S_pos).mp hwaHi
        have hmul := mul_le_mul hwb' hwa' (by positivity) (by positivity)
        have h1 : (wbLo : ℝ) * da ≤ db * (waHi : ℝ) := by nlinarith only [hmul, S_pos]
        linarith only [h1]
      have hdiff_nn : 0 ≤ (gs1Lo : ℝ) - (gs0Lo : ℝ) := by
        have : (gs0Lo : ℝ) ≤ (gs1Lo : ℝ) := Nat.cast_le.mpr hge; linarith only [this]
      push_cast
      have hstep : (((gs1Lo - gs0Lo) * wbLo / (waHi + wbLo) : ℕ) : ℝ) ≤
          ((gs1Lo : ℝ) - (gs0Lo : ℝ)) * (db / (da + db)) := by
        calc (((gs1Lo - gs0Lo) * wbLo / (waHi + wbLo) : ℕ) : ℝ)
            ≤ (((gs1Lo - gs0Lo) * wbLo : ℕ) : ℝ) / ((waHi + wbLo : ℕ) : ℝ) := hdiv
          _ = ((gs1Lo : ℝ) - (gs0Lo : ℝ)) * ((wbLo : ℝ) / ((waHi : ℝ) + (wbLo : ℝ))) := by
              push_cast [hsub]; ring
          _ ≤ ((gs1Lo : ℝ) - (gs0Lo : ℝ)) * (db / (da + db)) :=
              mul_le_mul_of_nonneg_left hrat hdiff_nn
      linarith only [hstep]
    · rw [if_neg hcond]
      have hlt : gs1Lo < gs0Lo := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_le] at hcond
        rcases hcond with h1 | h2
        · omega
        · omega
      have hltR : (gs1Lo : ℝ) ≤ (gs0Lo : ℝ) := Nat.cast_le.mpr (le_of_lt hlt)
      have hfrac0 : 0 ≤ db / (da + db) := div_nonneg (le_of_lt hdb) (by linarith only [hda, hdb])
      have hfrac1 : db / (da + db) ≤ 1 := (div_le_one (by linarith only [hda, hdb])).mpr (by linarith only [hda, hdb])
      nlinarith only [hltR, hfrac0, hfrac1]
  have hgs10_le : (gs10 : ℝ) ≤ (1 - da / (da + db)) * (gs0Lo : ℝ) + (da / (da + db)) * (gs1Lo : ℝ) := by
    dsimp [gs10]
    by_cases hcond : (decide (gs1Lo ≥ gs0Lo) && decide (waLo + wbHi > 0)) = true
    · rw [if_pos hcond]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hge, hpos⟩ := hcond
      have hdiv := natDiv_le_real ((gs1Lo - gs0Lo) * waLo) (waLo + wbHi) hpos
      have hsub : ((gs1Lo - gs0Lo : ℕ) : ℝ) = (gs1Lo : ℝ) - (gs0Lo : ℝ) := Nat.cast_sub hge
      have hrat : (waLo : ℝ) / ((waLo : ℝ) + (wbHi : ℝ)) ≤ da / (da + db) := by
        rw [div_le_div_iff₀ (by exact_mod_cast hpos) (by linarith only [hda, hdb])]
        have hwa' : (waLo : ℝ) ≤ da * (S : ℝ) := (div_le_iff₀ S_pos).mp hwaLo
        have hwb' : db * (S : ℝ) ≤ (wbHi : ℝ) := (le_div_iff₀ S_pos).mp hwbHi
        have hmul := mul_le_mul hwa' hwb' (by positivity) (by positivity)
        have h1 : (waLo : ℝ) * db ≤ da * (wbHi : ℝ) := by nlinarith only [hmul, S_pos]
        linarith only [h1]
      have hdiff_nn : 0 ≤ (gs1Lo : ℝ) - (gs0Lo : ℝ) := by
        have : (gs0Lo : ℝ) ≤ (gs1Lo : ℝ) := Nat.cast_le.mpr hge; linarith only [this]
      push_cast
      have hstep : (((gs1Lo - gs0Lo) * waLo / (waLo + wbHi) : ℕ) : ℝ) ≤
          ((gs1Lo : ℝ) - (gs0Lo : ℝ)) * (da / (da + db)) := by
        calc (((gs1Lo - gs0Lo) * waLo / (waLo + wbHi) : ℕ) : ℝ)
            ≤ (((gs1Lo - gs0Lo) * waLo : ℕ) : ℝ) / ((waLo + wbHi : ℕ) : ℝ) := hdiv
          _ = ((gs1Lo : ℝ) - (gs0Lo : ℝ)) * ((waLo : ℝ) / ((waLo : ℝ) + (wbHi : ℝ))) := by
              push_cast [hsub]; ring
          _ ≤ ((gs1Lo : ℝ) - (gs0Lo : ℝ)) * (da / (da + db)) :=
              mul_le_mul_of_nonneg_left hrat hdiff_nn
      linarith only [hstep]
    · rw [if_neg hcond]
      have hlt : gs1Lo < gs0Lo := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_le] at hcond
        rcases hcond with h1 | h2
        · omega
        · omega
      have hltR : (gs1Lo : ℝ) ≤ (gs0Lo : ℝ) := Nat.cast_le.mpr (le_of_lt hlt)
      have hfrac0 : 0 ≤ da / (da + db) := div_nonneg (le_of_lt hda) (by linarith only [hda, hdb])
      have hfrac1 : da / (da + db) ≤ 1 := (div_le_one (by linarith only [hda, hdb])).mpr (by linarith only [hda, hdb])
      nlinarith only [hltR, hfrac0, hfrac1]
  -- Bilinear weights w00, w11, w01, w10
  let w00 := (1 - t) * (1 - s)
  let w11 := t * s
  let w01 := (1 - t) * s
  let w10 := t * (1 - s)
  have hw00 : 0 ≤ w00 := mul_nonneg (by linarith) (by linarith)
  have hw11 : 0 ≤ w11 := mul_nonneg ht0 hs0
  have hw01 : 0 ≤ w01 := mul_nonneg (by linarith) hs0
  have hw10 : 0 ≤ w10 := mul_nonneg ht0 (by linarith)
  have hlam_bilin : (1 - lam) * (gs0Lo : ℝ) + lam * (gs1Lo : ℝ) =
      w00 * (gs0Lo : ℝ) + w11 * (gs1Lo : ℝ) +
      w01 * ((1 - db / (da + db)) * (gs0Lo : ℝ) + (db / (da + db)) * (gs1Lo : ℝ)) +
      w10 * ((1 - da / (da + db)) * (gs0Lo : ℝ) + (da / (da + db)) * (gs1Lo : ℝ)) := by
    dsimp [lam, w00, w11, w01, w10]
    field_simp [show da + db ≠ 0 by linarith]; ring
  have hgab_bilin : w00 * (gs0Lo : ℝ) + w11 * (gs1Lo : ℝ) + w01 * (gs01 : ℝ) + w10 * (gs10 : ℝ) ≤
      (S : ℝ) * gFun (a + b) := by
    have h1 := mul_le_mul_of_nonneg_left hgs01_le hw01
    have h2 := mul_le_mul_of_nonneg_left hgs10_le hw10
    linarith only [h1, h2, hlam_bilin, hgab_chord]
  -- Bilinear lower bound on R(u) * R(v)
  have hRu_t := hRu t ht0 ht1 ha_eq
  have hRv_s := hRv s hs0 hs1 hb_eq
  have hRprod : (w00 * (((ra0 * rb0) / S : ℕ) : ℝ) + w11 * (((ra1 * rb1) / S : ℕ) : ℝ) +
      w01 * (((ra0 * rb1) / S : ℕ) : ℝ) + w10 * (((ra1 * rb0) / S : ℕ) : ℝ)) ≤
      (S : ℝ) * (Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) / (u * v)) := by
    have hmul := mul_le_mul hRu_t hRv_s (by positivity)
      (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hu_pos))
    have hsqrt_mul : Real.sqrt (binEnt (Kcub u u)) / u * (Real.sqrt (binEnt (Kcub v v)) / v) =
        Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) / (u * v) := by
      rw [div_mul_div_comm, ← Real.sqrt_mul (binEnt_nonneg
        (le_of_lt (Kcub_pos hu_pos (le_of_lt hu_lt1) hu_pos (le_of_lt hu_lt1)))
        (le_of_lt (Kcub_lt_one hu_pos hu_lt1 hu_pos hu_lt1)))]
    rw [hsqrt_mul] at hmul
    have hmulS : ((1 - t) * (ra0 : ℝ) + t * (ra1 : ℝ)) * ((1 - s) * (rb0 : ℝ) + s * (rb1 : ℝ)) / (S : ℝ) ≤
        (S : ℝ) * (Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) / (u * v)) := by
      have h1 := mul_le_mul_of_nonneg_left hmul (le_of_lt S_pos)
      have h2 : (S : ℝ) * ((((1 - t) * (ra0 : ℝ) + t * (ra1 : ℝ)) / (S : ℝ)) *
          (((1 - s) * (rb0 : ℝ) + s * (rb1 : ℝ)) / (S : ℝ))) =
          ((1 - t) * (ra0 : ℝ) + t * (ra1 : ℝ)) * ((1 - s) * (rb0 : ℝ) + s * (rb1 : ℝ)) / (S : ℝ) := by
        field_simp [ne_of_gt S_pos]
      linarith only [h1, h2]
    have hexp : ((1 - t) * (ra0 : ℝ) + t * (ra1 : ℝ)) * ((1 - s) * (rb0 : ℝ) + s * (rb1 : ℝ)) / (S : ℝ) =
        w00 * (((ra0 * rb0 : ℕ) : ℝ) / (S : ℝ)) + w11 * (((ra1 * rb1 : ℕ) : ℝ) / (S : ℝ)) +
        w01 * (((ra0 * rb1 : ℕ) : ℝ) / (S : ℝ)) + w10 * (((ra1 * rb0 : ℕ) : ℝ) / (S : ℝ)) := by
      dsimp [w00, w11, w01, w10]; push_cast; ring
    have hd00 := natDiv_le_real (ra0 * rb0) S (by unfold S; omega)
    have hd11 := natDiv_le_real (ra1 * rb1) S (by unfold S; omega)
    have hd01 := natDiv_le_real (ra0 * rb1) S (by unfold S; omega)
    have hd10 := natDiv_le_real (ra1 * rb0) S (by unfold S; omega)
    have h00 := mul_le_mul_of_nonneg_left hd00 hw00
    have h11 := mul_le_mul_of_nonneg_left hd11 hw11
    have h01 := mul_le_mul_of_nonneg_left hd01 hw01
    have h10 := mul_le_mul_of_nonneg_left hd10 hw10
    linarith only [hmulS, hexp, h00, h11, h01, h10]
  -- Combine all 4 corner checks!
  have hc00R : 16201 * ((gta0Hi : ℝ) + (gtb0Hi : ℝ)) ≤ 16400 * (gs0Lo : ℝ) + 3600 * (((ra0 * rb0) / S : ℕ) : ℝ) := by
    exact_mod_cast le_of_lt hc00
  have hc11R : 16201 * ((gta1Hi : ℝ) + (gtb1Hi : ℝ)) ≤ 16400 * (gs1Lo : ℝ) + 3600 * (((ra1 * rb1) / S : ℕ) : ℝ) := by
    exact_mod_cast le_of_lt hc11
  have hc01R : 16201 * ((gta0Hi : ℝ) + (gtb1Hi : ℝ)) ≤ 16400 * (gs01 : ℝ) + 3600 * (((ra0 * rb1) / S : ℕ) : ℝ) := by
    exact_mod_cast le_of_lt hc01
  have hc10R : 16201 * ((gta1Hi : ℝ) + (gtb0Hi : ℝ)) ≤ 16400 * (gs10 : ℝ) + 3600 * (((ra1 * rb0) / S : ℕ) : ℝ) := by
    exact_mod_cast le_of_lt hc10
  have hrhs_bilin : (S : ℝ) * (gFun a + gFun b) ≤
      w00 * ((gta0Hi : ℝ) + (gtb0Hi : ℝ)) + w11 * ((gta1Hi : ℝ) + (gtb1Hi : ℝ)) +
      w01 * ((gta0Hi : ℝ) + (gtb1Hi : ℝ)) + w10 * ((gta1Hi : ℝ) + (gtb0Hi : ℝ)) := by
    have ha' : (S : ℝ) * gFun a ≤ (1 - t) * (gta0Hi : ℝ) + t * (gta1Hi : ℝ) := by
      simpa [mul_comm] using (le_div_iff₀ S_pos).mp hga_ub
    have hb' : (S : ℝ) * gFun b ≤ (1 - s) * (gtb0Hi : ℝ) + s * (gtb1Hi : ℝ) := by
      simpa [mul_comm] using (le_div_iff₀ S_pos).mp hgb_ub
    have hid : ((1 - t) * (gta0Hi : ℝ) + t * (gta1Hi : ℝ)) + ((1 - s) * (gtb0Hi : ℝ) + s * (gtb1Hi : ℝ)) =
        w00 * ((gta0Hi : ℝ) + (gtb0Hi : ℝ)) + w11 * ((gta1Hi : ℝ) + (gtb1Hi : ℝ)) +
        w01 * ((gta0Hi : ℝ) + (gtb1Hi : ℝ)) + w10 * ((gta1Hi : ℝ) + (gtb0Hi : ℝ)) := by
      dsimp [w00, w11, w01, w10]; ring
    linarith only [ha', hb', hid]
  have hmainS : 16201 * ((S : ℝ) * (gFun a + gFun b)) ≤
      16400 * ((S : ℝ) * gFun (a + b)) +
        3600 * ((S : ℝ) * (Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) / (u * v))) := by
    have hcomb := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hc00R hw00) (mul_le_mul_of_nonneg_left hc11R hw11))
      (add_le_add (mul_le_mul_of_nonneg_left hc01R hw01) (mul_le_mul_of_nonneg_left hc10R hw10))
    linarith only [hcomb, hrhs_bilin, hgab_bilin, hRprod]
  have hmain : (16201 / 20000) * (gFun a + gFun b) ≤
      (41 / 50) * gFun (a + b) + (9 / 50) * (Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) / (u * v)) := by
    nlinarith only [hmainS, S_pos]
  have hu_g : binEnt u / u = gFun a := by
    unfold gFun; dsimp [a]
    rw [neg_neg, Real.exp_neg, Real.exp_log hu_pos]; field_simp [ne_of_gt hu_pos]
  have hv_g : binEnt v / v = gFun b := by
    unfold gFun; dsimp [b]
    rw [neg_neg, Real.exp_neg, Real.exp_log hv_pos]; field_simp [ne_of_gt hv_pos]
  have huv_g : binEnt (u * v) / (u * v) = gFun (a + b) := by
    unfold gFun; dsimp [a, b]
    rw [Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hu_pos, Real.exp_log hv_pos]
    have : -(-Real.log u + -Real.log v) = Real.log u + Real.log v := by ring
    rw [this, Real.exp_add, Real.exp_log hu_pos, Real.exp_log hv_pos]
    field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]
  have hfin := mul_le_mul_of_nonneg_right hmain (le_of_lt (mul_pos hu_pos hv_pos))
  have hl : (16201 / 20000) * (gFun a + gFun b) * (u * v) =
      (16201 / 20000) * (v * binEnt u + u * binEnt v) := by
    rw [← hu_g, ← hv_g]; field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]
  have hr : ((41 / 50) * gFun (a + b) +
      (9 / 50) * (Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) / (u * v))) * (u * v) =
      (41 / 50) * binEnt (u * v) + (9 / 50) * Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) := by
    rw [← huv_g]; field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]
  linarith only [hfin, hl, hr]

lemma boxOk1_sound {u0p u0q u1p u1q v0p v0q v1p v1q ra0 ra1 rb0 rb1 : ℕ}
    (hu0p : 0 < u0p) (hu01 : u0p * u1q < u1p * u0q) (hu1q : u1p < u1q)
    (hv0p : 0 < v0p) (hv01 : v0p * v1q < v1p * v0q) (hv1q : v1p < v1q)
    (hok : boxOk1 u0p u0q u1p u1q v0p v0q v1p v1q ra0 ra1 rb0 rb1 = true)
    {u v : ℝ}
    (hu0 : (u0p : ℝ) / (u0q : ℝ) ≤ u) (hu1 : u ≤ (u1p : ℝ) / (u1q : ℝ))
    (hv0 : (v0p : ℝ) / (v0q : ℝ) ≤ v) (hv1 : v ≤ (v1p : ℝ) / (v1q : ℝ)) :
    (16201 / 20000) * (v * binEnt u + u * binEnt v) ≤
      (41 / 50) * binEnt (u * v) + (9 / 50) * Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) := by
  have hu1p : 0 < u1p := by
    by_contra h; simp only [not_lt, Nat.le_zero] at h; subst h; simp at hu01
  have hu0q : 0 < u0q := by
    by_contra h; simp only [not_lt, Nat.le_zero] at h; subst h; simp at hu01
  have hu0_lt : u0p < u0q := by nlinarith
  have hv1p : 0 < v1p := by
    by_contra h; simp only [not_lt, Nat.le_zero] at h; subst h; simp at hv01
  have hv0q : 0 < v0q := by
    by_contra h; simp only [not_lt, Nat.le_zero] at h; subst h; simp at hv01
  have hv0_lt : v0p < v0q := by nlinarith
  unfold boxOk1 at hok
  cases hga0 : gNat u1p u1q with | none => rw [hga0] at hok; simp at hok | some vga0 =>
  rcases vga0 with ⟨ga0, _⟩
  cases hga1 : gNat u0p u0q with | none => rw [hga0, hga1] at hok; simp at hok | some vga1 =>
  rcases vga1 with ⟨ga1, _⟩
  cases hgb0 : gNat v1p v1q with | none => rw [hga0, hga1, hgb0] at hok; simp at hok | some vgb0 =>
  rcases vgb0 with ⟨gb0, _⟩
  cases hgb1 : gNat v0p v0q with | none => rw [hga0, hga1, hgb0, hgb1] at hok; simp at hok | some vgb1 =>
  rcases vgb1 with ⟨gb1, _⟩
  rw [hga0, hga1, hgb0, hgb1] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hra0, hra1, hrb0, hrb1⟩, hcomm⟩ := hok
  -- Helper for 1D Mode-1 lower bound:
  have h1d : ∀ (x0p x0q x1p x1q r0 r1 g0 g0' g1 g1' : ℕ) (x : ℝ),
      0 < x0p → 0 < x0q → x0p < x0q → 0 < x1p → x1p < x1q → x0p * x1q < x1p * x0q →
      gNat x1p x1q = some (g0, g0') → gNat x0p x0q = some (g1, g1') →
      5 * r0 * r0 ≤ 8 * S * g0 → 5 * r1 * r1 ≤ 8 * S * g1 →
      (x0p : ℝ) / (x0q : ℝ) ≤ x → x ≤ (x1p : ℝ) / (x1q : ℝ) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        -Real.log x = (1 - t) * (-Real.log ((x1p : ℝ) / (x1q : ℝ))) + t * (-Real.log ((x0p : ℝ) / (x0q : ℝ))) →
        ((1 - t) * (r0 : ℝ) + t * (r1 : ℝ)) / (S : ℝ) ≤ Real.sqrt (binEnt (Kcub x x)) / x := by
    intro x0p x0q x1p x1q r0 r1 g0 g0' g1 g1' x hx0p hx0q hx0lt hx1p hx1lt hx01 hg0 hg1 hr0 hr1 hx0 hx1 t ht0 ht1 htx
    have hx0qR : (0 : ℝ) < (x0q : ℝ) := Nat.cast_pos.mpr hx0q
    have hx1qR : (0 : ℝ) < (x1q : ℝ) := Nat.cast_pos.mpr (lt_trans hx1p hx1lt)
    have hx0_pos : (0 : ℝ) < (x0p : ℝ) / (x0q : ℝ) := div_pos (Nat.cast_pos.mpr hx0p) hx0qR
    have hx1_pos : (0 : ℝ) < (x1p : ℝ) / (x1q : ℝ) := div_pos (Nat.cast_pos.mpr hx1p) hx1qR
    have hx1_lt1 : (x1p : ℝ) / (x1q : ℝ) < 1 := (div_lt_one hx1qR).mpr (Nat.cast_lt.mpr hx1lt)
    have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx0
    have hx_lt1 : x < 1 := lt_of_le_of_lt hx1 hx1_lt1
    have ha0_eq : -Real.log ((x1p : ℝ) / (x1q : ℝ)) = Real.log ((x1q : ℝ) / (x1p : ℝ)) := by
      rw [Real.log_div (ne_of_gt (Nat.cast_pos.mpr hx1p)) (ne_of_gt hx1qR),
        Real.log_div (ne_of_gt hx1qR) (ne_of_gt (Nat.cast_pos.mpr hx1p))]; ring
    have ha1_eq : -Real.log ((x0p : ℝ) / (x0q : ℝ)) = Real.log ((x0q : ℝ) / (x0p : ℝ)) := by
      rw [Real.log_div (ne_of_gt (Nat.cast_pos.mpr hx0p)) (ne_of_gt hx0qR),
        Real.log_div (ne_of_gt hx0qR) (ne_of_gt (Nat.cast_pos.mpr hx0p))]; ring
    obtain ⟨hgs0, _⟩ := gNat_sound hx1p hx1lt hg0
    obtain ⟨hgs1, _⟩ := gNat_sound hx0p hx0lt hg1
    have hr0_le : (r0 : ℝ) / (S : ℝ) ≤ Real.sqrt (8 / 5) * Real.sqrt (gFun (-Real.log ((x1p : ℝ) / (x1q : ℝ)))) := by
      rw [ha0_eq, ← Real.sqrt_mul (by norm_num)]
      apply Real.le_sqrt_of_sq_le
      have hR : 5 * (r0 : ℝ) * (r0 : ℝ) ≤ 8 * (S : ℝ) * (g0 : ℝ) := by exact_mod_cast hr0
      have hsq : ((r0 : ℝ) / (S : ℝ)) ^ 2 ≤ (8 / 5) * ((g0 : ℝ) / (S : ℝ)) := by
        have hden : (0 : ℝ) < 5 * (S : ℝ) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos S_pos)
        rw [← mul_le_mul_iff_left₀ hden]
        have hl : 5 * (S : ℝ) ^ 2 * ((r0 : ℝ) / (S : ℝ)) ^ 2 = 5 * (r0 : ℝ) * (r0 : ℝ) := by
          field_simp [ne_of_gt S_pos]
        have hr : 5 * (S : ℝ) ^ 2 * ((8 / 5) * ((g0 : ℝ) / (S : ℝ))) = 8 * (S : ℝ) * (g0 : ℝ) := by
          field_simp [ne_of_gt S_pos]
        linarith only [hR, hl, hr]
      linarith only [hsq, hgs0]
    have hr1_le : (r1 : ℝ) / (S : ℝ) ≤ Real.sqrt (8 / 5) * Real.sqrt (gFun (-Real.log ((x0p : ℝ) / (x0q : ℝ)))) := by
      rw [ha1_eq, ← Real.sqrt_mul (by norm_num)]
      apply Real.le_sqrt_of_sq_le
      have hR : 5 * (r1 : ℝ) * (r1 : ℝ) ≤ 8 * (S : ℝ) * (g1 : ℝ) := by exact_mod_cast hr1
      have hsq : ((r1 : ℝ) / (S : ℝ)) ^ 2 ≤ (8 / 5) * ((g1 : ℝ) / (S : ℝ)) := by
        have hden : (0 : ℝ) < 5 * (S : ℝ) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos S_pos)
        rw [← mul_le_mul_iff_left₀ hden]
        have hl : 5 * (S : ℝ) ^ 2 * ((r1 : ℝ) / (S : ℝ)) ^ 2 = 5 * (r1 : ℝ) * (r1 : ℝ) := by
          field_simp [ne_of_gt S_pos]
        have hr : 5 * (S : ℝ) ^ 2 * ((8 / 5) * ((g1 : ℝ) / (S : ℝ))) = 8 * (S : ℝ) * (g1 : ℝ) := by
          field_simp [ne_of_gt S_pos]
        linarith only [hR, hl, hr]
      linarith only [hsq, hgs1]
    have ha0_pos : 0 < -Real.log ((x1p : ℝ) / (x1q : ℝ)) := by linarith [Real.log_neg hx1_pos hx1_lt1]
    have ha01_le : -Real.log ((x1p : ℝ) / (x1q : ℝ)) ≤ -Real.log ((x0p : ℝ) / (x0q : ℝ)) := by
      have hx01R : (x0p : ℝ) / (x0q : ℝ) < (x1p : ℝ) / (x1q : ℝ) := by
        rw [div_lt_div_iff₀ hx0qR hx1qR]; exact_mod_cast hx01
      linarith [Real.log_lt_log hx0_pos hx01R]
    have hchord := sqrt_gFun_chord ha0_pos ha01_le ht0 ht1
    rw [← htx] at hchord
    have hcomb : ((1 - t) * (r0 : ℝ) + t * (r1 : ℝ)) / (S : ℝ) ≤
        Real.sqrt (8 / 5) * Real.sqrt (gFun (-Real.log x)) := by
      have h1 := add_le_add (mul_le_mul_of_nonneg_left hr0_le (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left hr1_le ht0)
      have h2 := mul_le_mul_of_nonneg_left hchord (Real.sqrt_nonneg (8 / 5))
      have hrew : ((1 - t) * (r0 : ℝ) + t * (r1 : ℝ)) / (S : ℝ) =
          (1 - t) * ((r0 : ℝ) / (S : ℝ)) + t * ((r1 : ℝ) / (S : ℝ)) := by ring
      linarith only [h1, h2, hrew]
    have hb2 := b2_ineq hx_pos hx_lt1
    have hgx : binEnt x / x = gFun (-Real.log x) := by
      unfold gFun; rw [neg_neg, Real.exp_neg, Real.exp_log hx_pos]
      field_simp [ne_of_gt hx_pos]
    have htop : Real.sqrt (8 / 5) * Real.sqrt (gFun (-Real.log x)) ≤ Real.sqrt (binEnt (Kcub x x)) / x := by
      rw [le_div_iff₀ hx_pos, ← Real.sqrt_mul (by norm_num)]
      apply Real.le_sqrt_of_sq_le
      have hsq : (Real.sqrt ((8 / 5) * gFun (-Real.log x)) * x) ^ 2 = (8 / 5) * x * binEnt x := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (le_of_lt (gFun_pos (by linarith [Real.log_neg hx_pos hx_lt1])))),
          ← hgx]
        field_simp [ne_of_gt hx_pos]
      rw [hsq]; exact hb2
    linarith only [hcomb, htop]
  exact boxOkCommon_sound hu0p hu01 hu1q hv0p hv01 hv1q hcomm hu0 hu1 hv0 hv1
    (h1d u0p u0q u1p u1q ra0 ra1 ga0 _ ga1 _ u hu0p hu0q hu0_lt hu1p hu1q hu01 hga0 hga1 hra0 hra1 hu0 hu1)
    (h1d v0p v0q v1p v1q rb0 rb1 gb0 _ gb1 _ v hv0p hv0q hv0_lt hv1p hv1q hv01 hgb0 hgb1 hrb0 hrb1 hv0 hv1)

lemma boxOk2_sound {u0p u0q u1p u1q v0p v0q v1p v1q sa sb : ℕ}
    (hu0p : 0 < u0p) (hu01 : u0p * u1q < u1p * u0q) (hu1q : u1p < u1q)
    (hv0p : 0 < v0p) (hv01 : v0p * v1q < v1p * v0q) (hv1q : v1p < v1q)
    (hok : boxOk2 u0p u0q u1p u1q v0p v0q v1p v1q sa sb = true)
    {u v : ℝ}
    (hu0 : (u0p : ℝ) / (u0q : ℝ) ≤ u) (hu1 : u ≤ (u1p : ℝ) / (u1q : ℝ))
    (hv0 : (v0p : ℝ) / (v0q : ℝ) ≤ v) (hv1 : v ≤ (v1p : ℝ) / (v1q : ℝ)) :
    (16201 / 20000) * (v * binEnt u + u * binEnt v) ≤
      (41 / 50) * binEnt (u * v) + (9 / 50) * Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) := by
  have hu1p : 0 < u1p := by
    by_contra h; simp only [not_lt, Nat.le_zero] at h; subst h; simp at hu01
  have hu0q : 0 < u0q := by
    by_contra h; simp only [not_lt, Nat.le_zero] at h; subst h; simp at hu01
  have hu0_lt : u0p < u0q := by nlinarith
  have hv1p : 0 < v1p := by
    by_contra h; simp only [not_lt, Nat.le_zero] at h; subst h; simp at hv01
  have hv0q : 0 < v0q := by
    by_contra h; simp only [not_lt, Nat.le_zero] at h; subst h; simp at hv01
  have hv0_lt : v0p < v0q := by nlinarith
  unfold boxOk2 at hok
  cases hha0 : hKdiagLoNat u0p u0q with | none => rw [hha0] at hok; simp at hok | some ha0 =>
  cases hha1 : hKdiagLoNat u1p u1q with | none => rw [hha0, hha1] at hok; simp at hok | some ha1 =>
  cases hhb0 : hKdiagLoNat v0p v0q with | none => rw [hha0, hha1, hhb0] at hok; simp at hok | some hb0 =>
  cases hhb1 : hKdiagLoNat v1p v1q with | none => rw [hha0, hha1, hhb0, hhb1] at hok; simp at hok | some hb1 =>
  cases hwa : logPosNat (u1p * u0q) (u1q * u0p) with | none => rw [hha0, hha1, hhb0, hhb1, hwa] at hok; simp at hok | some vwa =>
  rcases vwa with ⟨waLo, _⟩
  cases hwb : logPosNat (v1p * v0q) (v1q * v0p) with | none => rw [hha0, hha1, hhb0, hhb1, hwa, hwb] at hok; simp at hok | some vwb =>
  rcases vwb with ⟨wbLo, _⟩
  rw [hha0, hha1, hhb0, hhb1, hwa, hwb] at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hsa, hsb⟩, hcomm⟩ := hok
  have h1d : ∀ (x0p x0q x1p x1q sc h0 h1 wLo wHi : ℕ) (x : ℝ),
      0 < x0p → 0 < x0q → x0p < x0q → 0 < x1p → x1p < x1q → x0p * x1q < x1p * x0q →
      hKdiagLoNat x0p x0q = some h0 → hKdiagLoNat x1p x1q = some h1 →
      logPosNat (x1p * x0q) (x1q * x0p) = some (wLo, wHi) →
      sc * sc ≤ S * min h0 h1 →
      (x0p : ℝ) / (x0q : ℝ) ≤ x → x ≤ (x1p : ℝ) / (x1q : ℝ) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        -Real.log x = (1 - t) * (-Real.log ((x1p : ℝ) / (x1q : ℝ))) + t * (-Real.log ((x0p : ℝ) / (x0q : ℝ))) →
        ((1 - t) * (((sc * x1q) / x1p : ℕ) : ℝ) +
          t * (((((sc * x1q) / x1p) * (S + wLo)) / S : ℕ) : ℝ)) / (S : ℝ) ≤
          Real.sqrt (binEnt (Kcub x x)) / x := by
    intro x0p x0q x1p x1q sc h0 h1 wLo wHi x hx0p hx0q hx0lt hx1p hx1lt hx01 hh0 hh1 hw hsc hx0 hx1 t ht0 ht1 htx
    have hx0qR : (0 : ℝ) < (x0q : ℝ) := Nat.cast_pos.mpr hx0q
    have hx1qR : (0 : ℝ) < (x1q : ℝ) := Nat.cast_pos.mpr (lt_trans hx1p hx1lt)
    have hx0_pos : (0 : ℝ) < (x0p : ℝ) / (x0q : ℝ) := div_pos (Nat.cast_pos.mpr hx0p) hx0qR
    have hx1_pos : (0 : ℝ) < (x1p : ℝ) / (x1q : ℝ) := div_pos (Nat.cast_pos.mpr hx1p) hx1qR
    have hx1_lt1 : (x1p : ℝ) / (x1q : ℝ) < 1 := (div_lt_one hx1qR).mpr (Nat.cast_lt.mpr hx1lt)
    have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx0
    have hx_lt1 : x < 1 := lt_of_le_of_lt hx1 hx1_lt1
    have hh0_s := hKdiagLoNat_sound hx0p hx0lt hh0
    have hh1_s := hKdiagLoNat_sound hx1p hx1lt hh1
    have hK_lo : ((min h0 h1 : ℕ) : ℝ) / (S : ℝ) ≤ binEnt (Kcub x x) := by
      have hmin : ((min h0 h1 : ℕ) : ℝ) / (S : ℝ) ≤
          min (binEnt (Kcub ((x0p : ℝ) / (x0q : ℝ)) ((x0p : ℝ) / (x0q : ℝ))))
              (binEnt (Kcub ((x1p : ℝ) / (x1q : ℝ)) ((x1p : ℝ) / (x1q : ℝ)))) :=
        le_min
          (le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.min_le_left h0 h1)) (le_of_lt S_pos)) hh0_s)
          (le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.min_le_right h0 h1)) (le_of_lt S_pos)) hh1_s)
      have hmid := binEnt_min_le
        (Kcub_pos hx0_pos (le_of_lt (lt_of_le_of_lt (le_trans hx0 hx1) hx1_lt1))
          hx0_pos (le_of_lt (lt_of_le_of_lt (le_trans hx0 hx1) hx1_lt1)))
        (Kcub_diag_mono (le_of_lt hx0_pos) hx0 (le_of_lt hx_lt1))
        (Kcub_diag_mono (le_of_lt hx_pos) hx1 (le_of_lt hx1_lt1))
        (Kcub_lt_one hx1_pos hx1_lt1 hx1_pos hx1_lt1)
      exact le_trans hmin hmid
    have hsc_le : (sc : ℝ) / (S : ℝ) ≤ Real.sqrt (binEnt (Kcub x x)) := by
      apply Real.le_sqrt_of_sq_le
      have hR : (sc : ℝ) * (sc : ℝ) ≤ (S : ℝ) * ((min h0 h1 : ℕ) : ℝ) := by exact_mod_cast hsc
      have hsq : ((sc : ℝ) / (S : ℝ)) ^ 2 ≤ ((min h0 h1 : ℕ) : ℝ) / (S : ℝ) := by
        have hden : (0 : ℝ) < (S : ℝ) ^ 2 := sq_pos_of_pos S_pos
        rw [← mul_le_mul_iff_left₀ hden]
        have hl : (S : ℝ) ^ 2 * ((sc : ℝ) / (S : ℝ)) ^ 2 = (sc : ℝ) * (sc : ℝ) := by
          field_simp [ne_of_gt S_pos]
        have hr : (S : ℝ) ^ 2 * (((min h0 h1 : ℕ) : ℝ) / (S : ℝ)) = (S : ℝ) * ((min h0 h1 : ℕ) : ℝ) := by
          field_simp [ne_of_gt S_pos]
        linarith only [hR, hl, hr]
      linarith only [hsq, hK_lo]
    obtain ⟨hwLo_s, _⟩ := logPosNat_sound (Nat.mul_pos (lt_trans hx1p hx1lt) hx0p) (by nlinarith only [hx01]) hw
    have hdx_eq : (-Real.log ((x0p : ℝ) / (x0q : ℝ))) - (-Real.log ((x1p : ℝ) / (x1q : ℝ))) =
        Real.log (((x1p * x0q : ℕ) : ℝ) / ((x1q * x0p : ℕ) : ℝ)) := by
      have hx0pR : (0 : ℝ) < (x0p : ℝ) := Nat.cast_pos.mpr hx0p
      have hx1pR : (0 : ℝ) < (x1p : ℝ) := Nat.cast_pos.mpr hx1p
      rw [Real.log_div (ne_of_gt hx1pR) (ne_of_gt hx1qR),
        Real.log_div (ne_of_gt hx0pR) (ne_of_gt hx0qR)]
      push_cast
      rw [Real.log_div (ne_of_gt (mul_pos hx1pR hx0qR)) (ne_of_gt (mul_pos hx1qR hx0pR)),
        Real.log_mul (ne_of_gt hx1pR) (ne_of_gt hx0qR),
        Real.log_mul (ne_of_gt hx1qR) (ne_of_gt hx0pR)]
      ring
    rw [← hdx_eq] at hwLo_s
    set r0 := (sc * x1q) / x1p
    set r1 := (r0 * (S + wLo)) / S
    have hr0_le : (r0 : ℝ) / (S : ℝ) ≤ ((sc : ℝ) / (S : ℝ)) / ((x1p : ℝ) / (x1q : ℝ)) := by
      have hd := natDiv_le_real (sc * x1q) x1p hx1p
      calc (r0 : ℝ) / (S : ℝ) ≤ (((sc * x1q : ℕ) : ℝ) / (x1p : ℝ)) / (S : ℝ) :=
            div_le_div_of_nonneg_right hd (le_of_lt S_pos)
        _ = ((sc : ℝ) / (S : ℝ)) / ((x1p : ℝ) / (x1q : ℝ)) := by
            push_cast; field_simp [ne_of_gt S_pos, ne_of_gt hx1qR, ne_of_gt (Nat.cast_pos.mpr hx1p)]
    have hr1_le : (r1 : ℝ) ≤ (r0 : ℝ) * (1 + (wLo : ℝ) / (S : ℝ)) := by
      have hd := natDiv_le_real (r0 * (S + wLo)) S (by unfold S; omega)
      calc (r1 : ℝ) ≤ ((r0 * (S + wLo) : ℕ) : ℝ) / (S : ℝ) := hd
        _ = (r0 : ℝ) * (1 + (wLo : ℝ) / (S : ℝ)) := by push_cast; field_simp [ne_of_gt S_pos]
    have hlin : ((1 - t) * (r0 : ℝ) + t * (r1 : ℝ)) / (S : ℝ) ≤
        ((r0 : ℝ) / (S : ℝ)) * (1 + t * ((wLo : ℝ) / (S : ℝ))) := by
      have h1 : (1 - t) * (r0 : ℝ) + t * (r1 : ℝ) ≤ (1 - t) * (r0 : ℝ) + t * ((r0 : ℝ) * (1 + (wLo : ℝ) / (S : ℝ))) := by
        nlinarith only [ht0, hr1_le]
      have h2 : (1 - t) * (r0 : ℝ) + t * ((r0 : ℝ) * (1 + (wLo : ℝ) / (S : ℝ))) =
          (r0 : ℝ) * (1 + t * ((wLo : ℝ) / (S : ℝ))) := by ring
      rw [div_le_iff₀ S_pos]
      have h3 : ((r0 : ℝ) / (S : ℝ)) * (1 + t * ((wLo : ℝ) / (S : ℝ))) * (S : ℝ) =
          (r0 : ℝ) * (1 + t * ((wLo : ℝ) / (S : ℝ))) := by field_simp [ne_of_gt S_pos]
      linarith only [h1, h2, h3]
    have hexp_bound : 1 + t * ((wLo : ℝ) / (S : ℝ)) ≤
        Real.exp (t * ((-Real.log ((x0p : ℝ) / (x0q : ℝ))) - (-Real.log ((x1p : ℝ) / (x1q : ℝ))))) :=
      le_trans (by nlinarith only [ht0, hwLo_s]) (Real.add_one_le_exp _)
    have hinv_x : (1 / ((x1p : ℝ) / (x1q : ℝ))) *
        Real.exp (t * ((-Real.log ((x0p : ℝ) / (x0q : ℝ))) - (-Real.log ((x1p : ℝ) / (x1q : ℝ))))) =
        1 / x := by
      have h1 : 1 / ((x1p : ℝ) / (x1q : ℝ)) = Real.exp (-Real.log ((x1p : ℝ) / (x1q : ℝ))) := by
        rw [Real.exp_neg, Real.exp_log hx1_pos, one_div]
      rw [h1, ← Real.exp_add]
      have h2 : -Real.log ((x1p : ℝ) / (x1q : ℝ)) +
          t * ((-Real.log ((x0p : ℝ) / (x0q : ℝ))) - (-Real.log ((x1p : ℝ) / (x1q : ℝ)))) = -Real.log x := by
        linarith only [htx]
      rw [h2, Real.exp_neg, Real.exp_log hx_pos, one_div]
    calc ((1 - t) * (r0 : ℝ) + t * (r1 : ℝ)) / (S : ℝ)
        ≤ ((r0 : ℝ) / (S : ℝ)) * (1 + t * ((wLo : ℝ) / (S : ℝ))) := hlin
      _ ≤ (((sc : ℝ) / (S : ℝ)) / ((x1p : ℝ) / (x1q : ℝ))) *
            Real.exp (t * ((-Real.log ((x0p : ℝ) / (x0q : ℝ))) - (-Real.log ((x1p : ℝ) / (x1q : ℝ))))) :=
          mul_le_mul hr0_le hexp_bound
            (add_nonneg zero_le_one (mul_nonneg ht0 (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos))))
            (div_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)) (le_of_lt hx1_pos))
      _ = ((sc : ℝ) / (S : ℝ)) * ((1 / ((x1p : ℝ) / (x1q : ℝ))) *
            Real.exp (t * ((-Real.log ((x0p : ℝ) / (x0q : ℝ))) - (-Real.log ((x1p : ℝ) / (x1q : ℝ)))))) := by ring
      _ = ((sc : ℝ) / (S : ℝ)) / x := by rw [hinv_x]; ring
      _ ≤ Real.sqrt (binEnt (Kcub x x)) / x := div_le_div_of_nonneg_right hsc_le (le_of_lt hx_pos)
  exact boxOkCommon_sound hu0p hu01 hu1q hv0p hv01 hv1q hcomm hu0 hu1 hv0 hv1
    (h1d u0p u0q u1p u1q sa ha0 ha1 waLo _ u hu0p hu0q hu0_lt hu1p hu1q hu01 hha0 hha1 hwa hsa hu0 hu1)
    (h1d v0p v0q v1p v1q sb hb0 hb1 wbLo _ v hv0p hv0q hv0_lt hv1p hv1q hv01 hhb0 hhb1 hwb hsb hv0 hv1)

lemma checkBox_sound : ∀ t u0p u0q u1p u1q v0p v0q v1p v1q,
    0 < u0p → u0p * u1q < u1p * u0q → u1p < u1q →
    0 < v0p → v0p * v1q < v1p * v0q → v1p < v1q →
    checkBox t u0p u0q u1p u1q v0p v0q v1p v1q = true →
    ∀ u v : ℝ, (u0p : ℝ) / (u0q : ℝ) ≤ u → u ≤ (u1p : ℝ) / (u1q : ℝ) →
      (v0p : ℝ) / (v0q : ℝ) ≤ v → v ≤ (v1p : ℝ) / (v1q : ℝ) → u < v →
      (16201 / 20000) * (v * binEnt u + u * binEnt v) ≤
        (41 / 50) * binEnt (u * v) + (9 / 50) * Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) := by
  intro t
  induction t with
  | skip =>
    intro u0p u0q u1p u1q v0p v0q v1p v1q _ hu01 _ _ hv01 hv1q hok u v hu0 _ _ hv1 huv
    have hle : v1p * u0q ≤ u0p * v1q := of_decide_eq_true hok
    have hu0q : (0 : ℝ) < (u0q : ℝ) := by
      have : 0 < u0q := by by_contra h; simp only [not_lt, Nat.le_zero] at h; subst h; simp at hu01
      exact Nat.cast_pos.mpr this
    have hv1q' : (0 : ℝ) < (v1q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hleR : (v1p : ℝ) / (v1q : ℝ) ≤ (u0p : ℝ) / (u0q : ℝ) := by
      rw [div_le_div_iff₀ hv1q' hu0q]; exact_mod_cast hle
    linarith
  | leaf1 ra0 ra1 rb0 rb1 =>
    intro u0p u0q u1p u1q v0p v0q v1p v1q h1 h2 h3 h4 h5 h6 hok u v hu0 hu1 hv0 hv1 _
    exact boxOk1_sound h1 h2 h3 h4 h5 h6 hok hu0 hu1 hv0 hv1
  | leaf2 sa sb =>
    intro u0p u0q u1p u1q v0p v0q v1p v1q h1 h2 h3 h4 h5 h6 hok u v hu0 hu1 hv0 hv1 _
    exact boxOk2_sound h1 h2 h3 h4 h5 h6 hok hu0 hu1 hv0 hv1
  | splitU mp mq lo hi ihLo ihHi =>
    intro u0p u0q u1p u1q v0p v0q v1p v1q h1 h2 h3 h4 h5 h6 hok u v hu0 hu1 hv0 hv1 huv
    simp only [checkBox, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hmq, hlt1, hlt2⟩, hlo⟩, hhi⟩ := hok
    have hmp : 0 < mp := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hlt1
    have hmp_lt : mp < mq := by
      have hu1q_pos : 0 < u1q := by omega
      nlinarith only [h3, hlt2, hu1q_pos]
    by_cases hum : u ≤ (mp : ℝ) / (mq : ℝ)
    · exact ihLo u0p u0q mp mq v0p v0q v1p v1q h1 hlt1 hmp_lt h4 h5 h6 hlo u v hu0 hum hv0 hv1 huv
    · exact ihHi mp mq u1p u1q v0p v0q v1p v1q hmp hlt2 h3 h4 h5 h6 hhi u v (le_of_not_ge hum) hu1 hv0 hv1 huv
  | splitV mp mq lo hi ihLo ihHi =>
    intro u0p u0q u1p u1q v0p v0q v1p v1q h1 h2 h3 h4 h5 h6 hok u v hu0 hu1 hv0 hv1 huv
    simp only [checkBox, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hmq, hlt1, hlt2⟩, hlo⟩, hhi⟩ := hok
    have hmp : 0 < mp := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hlt1
    have hmp_lt : mp < mq := by
      have hv1q_pos : 0 < v1q := by omega
      nlinarith only [h6, hlt2, hv1q_pos]
    by_cases hvm : v ≤ (mp : ℝ) / (mq : ℝ)
    · exact ihLo u0p u0q u1p u1q v0p v0q mp mq h1 h2 h3 h4 hlt1 hmp_lt hlo u v hu0 hu1 hv0 hvm huv
    · exact ihHi u0p u0q u1p u1q mp mq v1p v1q h1 h2 h3 hmp hlt2 h6 hhi u v hu0 hu1 (le_of_not_ge hvm) hv1 huv

lemma ineq2_mixed_lt {u v : ℝ} (hu0 : 0 < u) (huv : u < v) (hv1 : v < 1) :
    (16201 / 20000) * (v * binEnt u + u * binEnt v) ≤
      (41 / 50) * binEnt (u * v) + (9 / 50) * Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) := by
  by_cases h1 : u ≤ 1 / 1000
  · exact ineq2_boundary1 hu0 h1 (le_of_lt huv) hv1
  push Not at h1
  by_cases h2 : 199 / 200 ≤ u
  · exact ineq2_boundary2 h2 (le_of_lt huv) hv1
  push Not at h2
  by_cases h3 : 9996 / 10000 ≤ v
  · exact ineq2_boundary3 hu0 (le_of_lt h2) h3 hv1
  push Not at h3
  exact checkBox_sound boxCert 1 1000 199 200 1 1000 9996 10000
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) boxCert_ok
    u v (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith) huv

lemma ineq2_mixed {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (16201 / 20000) * (v * binEnt u + u * binEnt v) ≤
      (41 / 50) * binEnt (u * v) + (9 / 50) * Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub v v)) := by
  by_cases hbd : u = 0 ∨ v = 0 ∨ u = 1 ∨ v = 1
  · rcases hbd with rfl | rfl | rfl | rfl
    · simp [binEnt_zero, Kcub_zero_left]
    · simp [binEnt_zero, Kcub_zero_left]
    · simp only [binEnt_one, Kcub_one_left, mul_zero, zero_mul, one_mul, add_zero, zero_add, Real.sqrt_zero]
      have := binEnt_nonneg hv0 hv1; linarith
    · simp only [binEnt_one, Kcub_one_left, mul_zero, mul_one, one_mul, add_zero, Real.sqrt_zero]
      have := binEnt_nonneg hu0 hu1; linarith
  push Not at hbd
  obtain ⟨hu_ne0, hv_ne0, hu_ne1, hv_ne1⟩ := hbd
  have hu0' : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_ne0)
  have hu1' : u < 1 := lt_of_le_of_ne hu1 hu_ne1
  have hv0' : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv_ne0)
  have hv1' : v < 1 := lt_of_le_of_ne hv1 hv_ne1
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact ineq2_mixed_lt hu0' hlt hv1'
  · -- Deduce diagonal u = v from u < v by continuity at v = u
    let F : ℝ → ℝ := fun w =>
      (41 / 50) * binEnt (u * w) + (9 / 50) * Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub w w)) -
        (16201 / 20000) * (w * binEnt u + u * binEnt w)
    have hcont : ContinuousAt F u := by
      have hc1 : ContinuousAt (fun w => binEnt (u * w)) u :=
        ContinuousAt.comp (g := binEnt) (f := fun w => u * w)
          (continuousAt_binEnt (mul_pos hu0' hu0') (by nlinarith only [hu0', hu1']))
          (continuousAt_const.mul continuousAt_id)
      have hcK : ContinuousAt (fun w => Kcub w w) u := by
        have heq : (fun w => Kcub w w) = fun w => w * w + (w ^ 2 * (1 - w)) * (w ^ 2 * (1 - w)) := rfl
        rw [heq]; fun_prop
      have hcbK : ContinuousAt (fun w => binEnt (Kcub w w)) u :=
        ContinuousAt.comp (g := binEnt) (f := fun w => Kcub w w)
          (continuousAt_binEnt (Kcub_pos hu0' hu1 hu0' hu1) (Kcub_lt_one hu0' hu1' hu0' hu1')) hcK
      have hc2 : ContinuousAt (fun w => Real.sqrt (binEnt (Kcub u u) * binEnt (Kcub w w))) u :=
        Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul hcbK)
      have hc3 : ContinuousAt (fun w => w * binEnt u + u * binEnt w) u :=
        (continuousAt_id.mul continuousAt_const).add
          (continuousAt_const.mul (continuousAt_binEnt hu0' hu1'))
      exact ((continuousAt_const.mul hc1).add (continuousAt_const.mul hc2)).sub
        (continuousAt_const.mul hc3)
    let seq : ℕ → ℝ := fun k => u + (1 - u) / ((k : ℝ) + 2)
    have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds u) := by
      have h0 : Filter.Tendsto (fun k : ℕ => (1 - u) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa [seq] using tendsto_const_nhds.add h0
    have hF_nonneg : ∀ k : ℕ, 0 ≤ F (seq k) := fun k => by
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hlt1 : u < seq k := by dsimp [seq]; linarith [div_pos (show 0 < 1 - u by linarith) hpos]
      have hlt2 : seq k < 1 := by
        dsimp [seq]
        have : (1 - u) / ((k : ℝ) + 2) < 1 - u := div_lt_self (by linarith) (by linarith)
        linarith
      dsimp [F]; linarith [ineq2_mixed_lt hu0' hlt1 hlt2]
    have hFu : 0 ≤ F u := ge_of_tendsto' (hcont.tendsto.comp hseq_tend) hF_nonneg
    dsimp [F] at hFu; linarith
  · have h := ineq2_mixed_lt hv0' hgt hu1'
    rw [mul_comm v u, mul_comm (binEnt (Kcub v v)) (binEnt (Kcub u u)), add_comm (u * binEnt v)] at h
    exact h

end MixedIneq

/- ### Section 4: Discrete Shannon Entropy, Sequential Coupling, and $C_{6a} > 0.38272$ -/

section DiscreteEntropy

/-- Discrete Shannon entropy of a weight function $P : \alpha \to \mathbb{R}$. -/
noncomputable def discEnt {α : Type*} [Fintype α] (P : α → ℝ) : ℝ :=
  ∑ x, eta (P x)

lemma eta_tangent {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    eta x ≤ eta m + (-1 - Real.log m) * (x - m) := by
  by_cases hx0 : x = 0
  · subst hx0; rw [eta_zero, eta_of_pos hm]; linarith
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  rw [eta_of_pos hx', eta_of_pos hm]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm hx')
  rw [Real.log_div (ne_of_gt hm) (ne_of_gt hx')] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hx')
  have hrew : x * (m / x - 1) = m - x := by field_simp [ne_of_gt hx']
  rw [hrew] at hmul
  linarith

lemma eta_sum_le {ι : Type*} (s : Finset ι) (w p : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hp : ∀ i ∈ s, 0 ≤ p i) :
    ∑ i ∈ s, w i * eta (p i) ≤ eta (∑ i ∈ s, w i * p i) := by
  set m := ∑ i ∈ s, w i * p i
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hp i hi)
  by_cases hm : m = 0
  · rw [hm, eta_zero]
    have hzero : ∀ i ∈ s, w i * p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (hw i hi) (hp i hi)).mp hm
    have hterm : ∀ i ∈ s, w i * eta (p i) = 0 := fun i hi => by
      rcases mul_eq_zero.mp (hzero i hi) with hwi | hpi
      · simp [hwi]
      · simp [hpi, eta_zero]
    rw [Finset.sum_eq_zero hterm]
  have hm' : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm)
  calc ∑ i ∈ s, w i * eta (p i)
      ≤ ∑ i ∈ s, w i * (eta m + (-1 - Real.log m) * (p i - m)) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (eta_tangent (hp i hi) hm') (hw i hi)
    _ = ∑ i ∈ s, (w i * eta m + (-1 - Real.log m) * (w i * p i - w i * m)) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ i ∈ s, w i) * eta m + (-1 - Real.log m) * ((∑ i ∈ s, w i * p i) - (∑ i ∈ s, w i) * m) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
          ← Finset.sum_mul]
    _ = eta m := by rw [hsum, one_mul, one_mul]; dsimp [m]; ring

lemma discEnt_le_log_card {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → ℝ) (S : Finset α) (hSne : S.Nonempty)
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (hsupp : ∀ x, x ∉ S → P x = 0) :
    discEnt P ≤ Real.log (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hsumS : ∑ x ∈ S, P x = 1 := by
    rw [← hP1]
    exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hsupp x hx
  have hentS : discEnt P = ∑ x ∈ S, eta (P x) := by
    unfold discEnt
    symm
    exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by rw [hsupp x hx, eta_zero]
  have hj := eta_sum_le S (fun _ => (1 : ℝ) / (S.card : ℝ)) P
    (fun _ _ => by positivity)
    (by simp [ne_of_gt hcard_pos])
    (fun x _ => hP0 x)
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsumS, mul_one, ← hentS] at hj
  have heta_inv : eta ((1 : ℝ) / (S.card : ℝ)) = ((1 : ℝ) / (S.card : ℝ)) * Real.log (S.card : ℝ) := by
    rw [eta_of_pos (div_pos one_pos hcard_pos), Real.log_div one_ne_zero (ne_of_gt hcard_pos),
      Real.log_one]; ring
  rw [heta_inv] at hj
  exact le_of_mul_le_mul_left hj (div_pos one_pos hcard_pos)

lemma discEnt_uniform {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (hSne : S.Nonempty) :
    discEnt (fun x => if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) = Real.log (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  unfold discEnt
  rw [show (∑ x : α, eta (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0)) =
      ∑ x ∈ S, eta ((1 : ℝ) / (S.card : ℝ)) by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by simp [hx, eta_zero])]
    exact Finset.sum_congr rfl fun x hx => by simp [hx]]
  rw [Finset.sum_const, nsmul_eq_mul, eta_of_pos (div_pos one_pos hcard_pos),
    Real.log_div one_ne_zero (ne_of_gt hcard_pos), Real.log_one]
  field_simp [ne_of_gt hcard_pos]
  ring

lemma discEnt_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → ℝ) :
    discEnt (fun a => P (e a)) = discEnt P :=
  Fintype.sum_equiv e _ _ fun _ => rfl

lemma discEnt_chain_rule {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → ℝ) (hP0 : ∀ p, 0 ≤ P p) :
    let Pα : α → ℝ := fun a => ∑ b, P (a, b)
    let Pcond : α → β → ℝ := fun a b => if Pα a = 0 then 0 else P (a, b) / Pα a
    discEnt P = discEnt Pα + ∑ a, Pα a * discEnt (Pcond a) := by
  dsimp only
  unfold discEnt
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  set pa := ∑ b, P (a, b)
  have hpa0 : 0 ≤ pa := Finset.sum_nonneg fun b _ => hP0 (a, b)
  by_cases hpa : pa = 0
  · have hzero : ∀ b, P (a, b) = 0 := fun b =>
      (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hP0 (a, b')).mp hpa b (Finset.mem_univ b)
    simp [hzero, eta_zero]
  have hpa' : 0 < pa := lt_of_le_of_ne hpa0 (Ne.symm hpa)
  have hterm : ∀ b, eta (P (a, b)) = pa * eta (P (a, b) / pa) + (P (a, b) / pa) * eta pa := fun b => by
    have hmul := eta_mul hpa0 (div_nonneg (hP0 (a, b)) hpa0)
    rwa [mul_div_cancel₀ _ hpa] at hmul
  have hsum_cond : ∑ b : β, P (a, b) / pa = 1 := by
    rw [← Finset.sum_div]; exact div_self hpa
  calc ∑ b : β, eta (P (a, b))
      = ∑ b : β, (pa * eta (P (a, b) / pa) + (P (a, b) / pa) * eta pa) :=
        Finset.sum_congr rfl fun b _ => hterm b
    _ = pa * (∑ b : β, eta (P (a, b) / pa)) + (∑ b : β, P (a, b) / pa) * eta pa := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = eta pa + pa * ∑ b : β, eta (if pa = 0 then 0 else P (a, b) / pa) := by
        simp [hpa, hsum_cond, add_comm]

lemma discEnt_cond_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (P : α × β → ℝ) (g : α → γ) (hP0 : ∀ p, 0 ≤ P p) :
    let Pα : α → ℝ := fun a => ∑ b, P (a, b)
    let Pcond : α → β → ℝ := fun a b => if Pα a = 0 then 0 else P (a, b) / Pα a
    let Q : γ × β → ℝ := fun cb => ∑ a ∈ Finset.univ.filter (fun a => g a = cb.1), P (a, cb.2)
    let Qγ : γ → ℝ := fun c => ∑ b, Q (c, b)
    let Qcond : γ → β → ℝ := fun c b => if Qγ c = 0 then 0 else Q (c, b) / Qγ c
    ∑ a, Pα a * discEnt (Pcond a) ≤ ∑ c, Qγ c * discEnt (Qcond c) := by
  dsimp only
  have hgroup : ∑ a : α, (∑ b, P (a, b)) * discEnt (fun b => if (∑ b', P (a, b')) = 0 then 0 else P (a, b) / (∑ b', P (a, b'))) =
      ∑ c : γ, ∑ a ∈ Finset.univ.filter (fun a => g a = c),
        (∑ b, P (a, b)) * discEnt (fun b => if (∑ b', P (a, b')) = 0 then 0 else P (a, b) / (∑ b', P (a, b'))) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [hgroup]
  refine Finset.sum_le_sum fun c _ => ?_
  set s := Finset.univ.filter (fun a : α => g a = c)
  set qc := ∑ b : β, ∑ a ∈ s, P (a, b)
  have hqc_eq : qc = ∑ a ∈ s, ∑ b : β, P (a, b) := Finset.sum_comm
  have hqc0 : 0 ≤ qc := Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => hP0 (a, b)
  by_cases hqc : qc = 0
  · have hzero : ∀ a ∈ s, ∑ b : β, P (a, b) = 0 := by
      rw [hqc_eq] at hqc
      exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => hP0 (a, b)).mp hqc
    have hlhs0 : ∑ a ∈ s, (∑ b, P (a, b)) *
        discEnt (fun b => if (∑ b', P (a, b')) = 0 then 0 else P (a, b) / (∑ b', P (a, b'))) = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [hzero a ha, zero_mul]
    rw [hlhs0]
    change 0 ≤ qc * discEnt _
    rw [hqc, zero_mul]
  have hqc' : 0 < qc := lt_of_le_of_ne hqc0 (Ne.symm hqc)
  unfold discEnt
  rw [Finset.mul_sum]
  have hlhs_swap : ∑ a ∈ s, (∑ b, P (a, b)) *
      ∑ b : β, eta (if (∑ b', P (a, b')) = 0 then 0 else P (a, b) / (∑ b', P (a, b'))) =
      ∑ b : β, ∑ a ∈ s, (∑ b', P (a, b')) *
        eta (if (∑ b', P (a, b')) = 0 then 0 else P (a, b) / (∑ b', P (a, b'))) := by
    simp only [Finset.mul_sum]; exact Finset.sum_comm
  rw [hlhs_swap]
  refine Finset.sum_le_sum fun b _ => ?_
  have hw_sum : ∑ a ∈ s, (∑ b', P (a, b')) / qc = 1 := by
    rw [← Finset.sum_div, ← hqc_eq]; exact div_self hqc
  have hj := eta_sum_le s
    (fun a => (∑ b', P (a, b')) / qc)
    (fun a => if (∑ b', P (a, b')) = 0 then 0 else P (a, b) / (∑ b', P (a, b')))
    (fun a _ => div_nonneg (Finset.sum_nonneg fun b' _ => hP0 (a, b')) hqc0)
    hw_sum
    (fun a _ => by
      split_ifs
      · exact le_rfl
      · exact div_nonneg (hP0 (a, b)) (Finset.sum_nonneg fun b' _ => hP0 (a, b')))
  have havg : ∑ a ∈ s, ((∑ b', P (a, b')) / qc) *
      (if (∑ b', P (a, b')) = 0 then 0 else P (a, b) / (∑ b', P (a, b'))) =
      (∑ a ∈ s, P (a, b)) / qc := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hpa : ∑ b', P (a, b') = 0
    · have hpab : P (a, b) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hP0 (a, b')).mp hpa b (Finset.mem_univ b)
      simp [hpa, hpab]
    · simp only [if_neg hpa]; field_simp [hpa, hqc]
  rw [havg] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hqc0
  rw [Finset.mul_sum] at hmul
  have hlhs_eq : ∑ a ∈ s, qc * (((∑ b', P (a, b')) / qc) *
      eta (if (∑ b', P (a, b')) = 0 then 0 else P (a, b) / (∑ b', P (a, b')))) =
      ∑ a ∈ s, (∑ b', P (a, b')) *
      eta (if (∑ b', P (a, b')) = 0 then 0 else P (a, b) / (∑ b', P (a, b'))) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp [hqc]
  rw [hlhs_eq] at hmul
  change _ ≤ qc * eta (if qc = 0 then 0 else (∑ a ∈ s, P (a, b)) / qc)
  rw [if_neg hqc]
  exact hmul

lemma discEnt_bool (q : Bool → ℝ) (hq : q false + q true = 1) :
    discEnt q = binEnt (q false) := by
  unfold discEnt binEnt
  have htrue : q true = 1 - q false := by linarith
  rw [Fintype.sum_bool, htrue, add_comm]

/- #### Sequential Conditionally i.i.d. Coupling on `Fin n → Bool` -/

/-- Equivalence splitting `Fin (n + 1) → Bool` into prefix and last coordinate. -/
def snocEquiv (n : ℕ) : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun x := (Fin.init x, x (Fin.last n))
  left_inv p := by
    ext i
    · simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  right_inv x := Fin.snoc_init_self x

/-- Prefix marginal of a distribution on `Fin (n + 1) → Bool`. -/
def prefixDist {n : ℕ} (P : (Fin (n + 1) → Bool) → ℝ) (x' : Fin n → Bool) : ℝ :=
  P (Fin.snoc x' false) + P (Fin.snoc x' true)

/-- Conditional probability that the last coordinate is `false` given the prefix. -/
noncomputable def condFalse {n : ℕ} (P : (Fin (n + 1) → Bool) → ℝ) (x' : Fin n → Bool) : ℝ :=
  if prefixDist P x' = 0 then 0 else P (Fin.snoc x' false) / prefixDist P x'

/-- Single-bit transition probability for latent sign `bw : Bool` and perturbation `f`. -/
def stepT (f : ℝ → ℝ) (bw : Bool) (u : ℝ) (bx : Bool) : ℝ :=
  match bw, bx with
  | false, false => u + f u
  | false, true  => 1 - u - f u
  | true,  false => u - f u
  | true,  true  => 1 - u + f u

/-- Probability of bitstring `x` under latent sign vector `w` in the sequential coupling. -/
noncomputable def chainP (f : ℝ → ℝ) : ∀ {n : ℕ}, ((Fin n → Bool) → ℝ) →
    (Fin n → Bool) → (Fin n → Bool) → ℝ
  | 0, _, _, _ => 1
  | _ + 1, P, w, x =>
    chainP f (prefixDist P) (Fin.init w) (Fin.init x) *
      stepT f (w (Fin.last _)) (condFalse P (Fin.init x)) (x (Fin.last _))

/-- Joint conditionally i.i.d. distribution $Q_f(x, y) = 2^{-n} \sum_w \mathrm{chainP}_f(w, x) \mathrm{chainP}_f(w, y)$. -/
noncomputable def jointQ (f : ℝ → ℝ) {n : ℕ} (P : (Fin n → Bool) → ℝ)
    (x y : Fin n → Bool) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ w : Fin n → Bool, chainP f P w x * chainP f P w y

/-- Coordinatewise Boolean OR (representing set union). -/
def bitOr {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => x i || y i

/-- Pushforward distribution of $X \cup Y$ when $(X, Y) \sim Q_f$. -/
noncomputable def unionDist (f : ℝ → ℝ) {n : ℕ} (P : (Fin n → Bool) → ℝ)
    (z : Fin n → Bool) : ℝ :=
  ∑ xy : (Fin n → Bool) × (Fin n → Bool),
    if bitOr xy.1 xy.2 = z then jointQ f P xy.1 xy.2 else 0

lemma prefixDist_nonneg {n : ℕ} {P : (Fin (n + 1) → Bool) → ℝ} (hP0 : ∀ x, 0 ≤ P x) (x' : Fin n → Bool) :
    0 ≤ prefixDist P x' :=
  add_nonneg (hP0 _) (hP0 _)

lemma sum_prefixDist {n : ℕ} {P : (Fin (n + 1) → Bool) → ℝ} (hP1 : ∑ x, P x = 1) :
    ∑ x' : Fin n → Bool, prefixDist P x' = 1 := by
  rw [← hP1, ← Fintype.sum_equiv (snocEquiv n) (fun p => P (snocEquiv n p)) P (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Fintype.sum_bool, add_comm]; rfl

lemma condFalse_bounds {n : ℕ} {P : (Fin (n + 1) → Bool) → ℝ} (hP0 : ∀ x, 0 ≤ P x) (x' : Fin n → Bool) :
    0 ≤ condFalse P x' ∧ condFalse P x' ≤ 1 := by
  unfold condFalse prefixDist
  split_ifs with h
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < P (Fin.snoc x' false) + P (Fin.snoc x' true) :=
      lt_of_le_of_ne (add_nonneg (hP0 _) (hP0 _)) (Ne.symm h)
    exact ⟨div_nonneg (hP0 _) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith [hP0 (Fin.snoc x' true)])⟩

lemma stepT_nonneg {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ f u ∧ f u ≤ u * (1 - u))
    (bw : Bool) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (bx : Bool) :
    0 ≤ stepT f bw u bx := by
  obtain ⟨hf0, hf1⟩ := hf u hu0 hu1
  have hf_u : f u ≤ u := by nlinarith
  have hf_1u : f u ≤ 1 - u := by nlinarith
  cases bw <;> cases bx <;> simp only [stepT] <;> linarith

lemma stepT_avg {f : ℝ → ℝ} (u : ℝ) (bx : Bool) :
    (stepT f false u bx + stepT f true u bx) / 2 = if bx = false then u else 1 - u := by
  cases bx <;> simp [stepT]

lemma stepT_sum_bx {f : ℝ → ℝ} (bw : Bool) (u : ℝ) :
    stepT f bw u false + stepT f bw u true = 1 := by
  cases bw <;> simp [stepT]

lemma stepT_zero_false {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ f u ∧ f u ≤ u * (1 - u)) (bw : Bool) :
    stepT f bw 0 false = 0 := by
  have h0 : f 0 = 0 := by obtain ⟨a, b⟩ := hf 0 le_rfl zero_le_one; linarith
  cases bw <;> simp [stepT, h0]

lemma stepT_one_true {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ f u ∧ f u ≤ u * (1 - u)) (bw : Bool) :
    stepT f bw 1 true = 0 := by
  have h1 : f 1 = 0 := by obtain ⟨a, b⟩ := hf 1 zero_le_one le_rfl; linarith
  cases bw <;> simp [stepT, h1]

lemma chainP_nonneg {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ f u ∧ f u ≤ u * (1 - u)) :
    ∀ {n : ℕ} (P : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ P x) → ∀ w x, 0 ≤ chainP f P w x := by
  intro n
  induction n with
  | zero => intro _ _ _ _; simp [chainP]
  | succ m ih =>
    intro P hP0 w x
    unfold chainP
    have ⟨hu0, hu1⟩ := condFalse_bounds hP0 (Fin.init x)
    exact mul_nonneg (ih (prefixDist P) (prefixDist_nonneg hP0) _ _) (stepT_nonneg hf _ hu0 hu1 _)

lemma chainP_avg {f : ℝ → ℝ} :
    ∀ {n : ℕ} (P : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ P x) → (∑ x, P x = 1) →
      ∀ x, (1 / (2 : ℝ) ^ n) * ∑ w : Fin n → Bool, chainP f P w x = P x := by
  intro n
  induction n with
  | zero =>
    intro P _ hP1 x
    have huniq : ∀ y : Fin 0 → Bool, y = x := fun y => Subsingleton.elim y x
    have hsum : ∑ y : Fin 0 → Bool, P y = P x := by
      rw [Fintype.sum_eq_single x (fun y hy => absurd (huniq y) hy)]
    have hw : ∑ w : Fin 0 → Bool, chainP f P w x = 1 := by
      simp [chainP]
    rw [hw]; norm_num; linarith
  | succ m ih =>
    intro P hP0 hP1 x
    have hsum_split : ∑ w : Fin (m + 1) → Bool, chainP f P w x =
        (∑ w' : Fin m → Bool, chainP f (prefixDist P) w' (Fin.init x)) *
          (stepT f false (condFalse P (Fin.init x)) (x (Fin.last m)) +
            stepT f true (condFalse P (Fin.init x)) (x (Fin.last m))) := by
      rw [← Fintype.sum_equiv (snocEquiv m) (fun p => chainP f P (snocEquiv m p) x) _ (fun _ => rfl),
        Fintype.sum_prod_type]
      simp only [chainP, snocEquiv, Equiv.coe_fn_mk, Fin.init_snoc, Fin.snoc_last, Fintype.sum_bool]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w' _ => by ring
    rw [hsum_split]
    have havg_step := stepT_avg (f := f) (condFalse P (Fin.init x)) (x (Fin.last m))
    have hpow : (1 / (2 : ℝ) ^ (m + 1)) *
        ((∑ w' : Fin m → Bool, chainP f (prefixDist P) w' (Fin.init x)) *
          (stepT f false (condFalse P (Fin.init x)) (x (Fin.last m)) +
            stepT f true (condFalse P (Fin.init x)) (x (Fin.last m)))) =
        ((1 / (2 : ℝ) ^ m) * ∑ w' : Fin m → Bool, chainP f (prefixDist P) w' (Fin.init x)) *
          ((stepT f false (condFalse P (Fin.init x)) (x (Fin.last m)) +
            stepT f true (condFalse P (Fin.init x)) (x (Fin.last m))) / 2) := by
      rw [pow_succ]; ring
    rw [hpow, ih (prefixDist P) (prefixDist_nonneg hP0) (sum_prefixDist hP1) (Fin.init x), havg_step]
    have hx_eq : Fin.snoc (Fin.init x) (x (Fin.last m)) = x := Fin.snoc_init_self x
    by_cases hp : prefixDist P (Fin.init x) = 0
    · have h0f : P (Fin.snoc (Fin.init x) false) = 0 := by unfold prefixDist at hp; linarith [hP0 (Fin.snoc (Fin.init x) false), hP0 (Fin.snoc (Fin.init x) true)]
      have h0t : P (Fin.snoc (Fin.init x) true) = 0 := by unfold prefixDist at hp; linarith [hP0 (Fin.snoc (Fin.init x) false), hP0 (Fin.snoc (Fin.init x) true)]
      rw [hp, zero_mul, ← hx_eq]
      cases hlast : x (Fin.last m)
      · exact h0f.symm
      · exact h0t.symm
    · unfold condFalse
      rw [if_neg hp]
      cases hlast : x (Fin.last m)
      · simp only [↓reduceIte]; rw [mul_div_cancel₀ _ hp, ← hlast, hx_eq]
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have h1 : prefixDist P (Fin.init x) * (1 - P (Fin.snoc (Fin.init x) false) / prefixDist P (Fin.init x)) =
            P (Fin.snoc (Fin.init x) true) := by
          unfold prefixDist at hp ⊢; field_simp [hp]; ring
        rw [h1, ← hlast, hx_eq]

lemma chainP_zero_of_P_zero' {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ f u ∧ f u ≤ u * (1 - u)) :
    ∀ {n : ℕ} (P : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ P x) → (∑ x, P x = 1) →
      ∀ w x, P x = 0 → chainP f P w x = 0 := by
  intro n
  induction n with
  | zero =>
    intro P _ hP1 _ x hPx
    have hsum : ∑ y : Fin 0 → Bool, P y = P x :=
      Fintype.sum_eq_single x fun y hy => absurd (Subsingleton.elim y x) hy
    linarith
  | succ m ih =>
    intro P hP0 hP1 w x hPx
    unfold chainP
    by_cases hp : prefixDist P (Fin.init x) = 0
    · rw [ih (prefixDist P) (prefixDist_nonneg hP0) (sum_prefixDist hP1) (Fin.init w) (Fin.init x) hp, zero_mul]
    · have hx_eq : Fin.snoc (Fin.init x) (x (Fin.last m)) = x := Fin.snoc_init_self x
      cases hlast : x (Fin.last m)
      · have hf0 : P (Fin.snoc (Fin.init x) false) = 0 := by rw [← hlast, hx_eq]; exact hPx
        have hcf : condFalse P (Fin.init x) = 0 := by unfold condFalse; simp [hp, hf0]
        rw [hcf, stepT_zero_false hf, mul_zero]
      · have ht0 : P (Fin.snoc (Fin.init x) true) = 0 := by rw [← hlast, hx_eq]; exact hPx
        have hcf : condFalse P (Fin.init x) = 1 := by
          unfold condFalse prefixDist at hp ⊢
          rw [if_neg hp, ht0, add_zero]
          exact div_self (fun hz => hp (by rw [hz, ht0, add_zero]))
        rw [hcf, stepT_one_true hf, mul_zero]

lemma chainP_sum_x {f : ℝ → ℝ} :
    ∀ {n : ℕ} (P : (Fin n → Bool) → ℝ) (w : Fin n → Bool),
      ∑ x : Fin n → Bool, chainP f P w x = 1 := by
  intro n
  induction n with
  | zero => intro P w; simp [chainP]
  | succ m ih =>
    intro P w
    rw [← Fintype.sum_equiv (snocEquiv m) (fun p => chainP f P w (snocEquiv m p)) _ (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [chainP, snocEquiv, Equiv.coe_fn_mk, Fin.init_snoc, Fin.snoc_last,
      Fintype.sum_bool, ← Finset.mul_sum, add_comm (stepT _ _ _ true)]
    simp only [stepT_sum_bx, mul_one]
    exact ih (prefixDist P) (Fin.init w)

lemma jointQ_nonneg {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ f u ∧ f u ≤ u * (1 - u))
    {n : ℕ} (P : (Fin n → Bool) → ℝ) (hP0 : ∀ x, 0 ≤ P x) (x y : Fin n → Bool) :
    0 ≤ jointQ f P x y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ =>
    mul_nonneg (chainP_nonneg hf P hP0 w x) (chainP_nonneg hf P hP0 w y))

lemma jointQ_sum_one {f : ℝ → ℝ} {n : ℕ} (P : (Fin n → Bool) → ℝ) :
    ∑ xy : (Fin n → Bool) × (Fin n → Bool), jointQ f P xy.1 xy.2 = 1 := by
  unfold jointQ
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  have hswap : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ w : Fin n → Bool, chainP f P w x * chainP f P w y =
      ∑ w : Fin n → Bool, (∑ x : Fin n → Bool, chainP f P w x) * (∑ y : Fin n → Bool, chainP f P w y) := by
    calc ∑ x, ∑ y, ∑ w, chainP f P w x * chainP f P w y
        = ∑ x, ∑ w, ∑ y, chainP f P w x * chainP f P w y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ w, ∑ x, ∑ y, chainP f P w x * chainP f P w y := Finset.sum_comm
      _ = ∑ w, (∑ x, chainP f P w x) * (∑ y, chainP f P w y) :=
          Finset.sum_congr rfl fun w _ => by simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hswap]
  simp only [chainP_sum_x, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

lemma jointQ_succ {f : ℝ → ℝ} {n : ℕ} (P : (Fin (n + 1) → Bool) → ℝ)
    (x' y' : Fin n → Bool) (bx by_ : Bool) :
    jointQ f P (Fin.snoc x' bx) (Fin.snoc y' by_) =
      jointQ f (prefixDist P) x' y' *
        ((stepT f false (condFalse P x') bx * stepT f false (condFalse P y') by_ +
          stepT f true (condFalse P x') bx * stepT f true (condFalse P y') by_) / 2) := by
  unfold jointQ
  rw [← Fintype.sum_equiv (snocEquiv n)
      (fun p => chainP f P (snocEquiv n p) (Fin.snoc x' bx) * chainP f P (snocEquiv n p) (Fin.snoc y' by_))
      _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [chainP, snocEquiv, Equiv.coe_fn_mk, Fin.init_snoc, Fin.snoc_last, Fintype.sum_bool]
  have hfac : ∑ w' : Fin n → Bool,
      (chainP f (prefixDist P) w' x' * stepT f true (condFalse P x') bx *
          (chainP f (prefixDist P) w' y' * stepT f true (condFalse P y') by_) +
        chainP f (prefixDist P) w' x' * stepT f false (condFalse P x') bx *
          (chainP f (prefixDist P) w' y' * stepT f false (condFalse P y') by_)) =
      (∑ w' : Fin n → Bool, chainP f (prefixDist P) w' x' * chainP f (prefixDist P) w' y') *
        (stepT f false (condFalse P x') bx * stepT f false (condFalse P y') by_ +
          stepT f true (condFalse P x') bx * stepT f true (condFalse P y') by_) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w' _ => ?_; ring
  rw [hfac, pow_succ]; ring

lemma jointQ_zero_indep {n : ℕ} (P : (Fin n → Bool) → ℝ) (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (x y : Fin n → Bool) :
    jointQ (fun _ => 0) P x y = P x * P y := by
  have hchain : ∀ {m : ℕ} (Q : (Fin m → Bool) → ℝ), (∀ z, 0 ≤ Q z) → (∑ z, Q z = 1) →
      ∀ w z, chainP (fun _ => 0) Q w z = Q z := by
    intro m
    induction m with
    | zero =>
      intro Q _ hQ1 w z
      have : ∑ u : Fin 0 → Bool, Q u = Q z :=
        Fintype.sum_eq_single z fun u hu => absurd (Subsingleton.elim u z) hu
      simp [chainP]; linarith
    | succ k ih =>
      intro Q hQ0 hQ1 w z
      unfold chainP
      rw [ih (prefixDist Q) (prefixDist_nonneg hQ0) (sum_prefixDist hQ1)]
      have hst : stepT (fun _ => 0) (w (Fin.last k)) (condFalse Q (Fin.init z)) (z (Fin.last k)) =
          if z (Fin.last k) = false then condFalse Q (Fin.init z) else 1 - condFalse Q (Fin.init z) := by
        cases w (Fin.last k) <;> cases z (Fin.last k) <;> simp [stepT]
      rw [hst]
      have hz_eq : Fin.snoc (Fin.init z) (z (Fin.last k)) = z := Fin.snoc_init_self z
      by_cases hp : prefixDist Q (Fin.init z) = 0
      · have h0f : Q (Fin.snoc (Fin.init z) false) = 0 := by
          unfold prefixDist at hp; linarith [hQ0 (Fin.snoc (Fin.init z) false), hQ0 (Fin.snoc (Fin.init z) true)]
        have h0t : Q (Fin.snoc (Fin.init z) true) = 0 := by
          unfold prefixDist at hp; linarith [hQ0 (Fin.snoc (Fin.init z) false), hQ0 (Fin.snoc (Fin.init z) true)]
        rw [hp, zero_mul, ← hz_eq]
        cases hlast : z (Fin.last k)
        · exact h0f.symm
        · exact h0t.symm
      · unfold condFalse; rw [if_neg hp]
        cases hlast : z (Fin.last k)
        · simp only [↓reduceIte]; rw [mul_div_cancel₀ _ hp, ← hlast, hz_eq]
        · simp only [Bool.true_eq_false, ↓reduceIte]
          have h1 : prefixDist Q (Fin.init z) * (1 - Q (Fin.snoc (Fin.init z) false) / prefixDist Q (Fin.init z)) =
              Q (Fin.snoc (Fin.init z) true) := by unfold prefixDist at hp ⊢; field_simp [hp]; ring
          rw [h1, ← hlast, hz_eq]
  unfold jointQ
  simp only [hchain P hP0 hP1, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

lemma unionDist_nonneg {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ f u ∧ f u ≤ u * (1 - u))
    {n : ℕ} (P : (Fin n → Bool) → ℝ) (hP0 : ∀ x, 0 ≤ P x) (z : Fin n → Bool) :
    0 ≤ unionDist f P z :=
  Finset.sum_nonneg fun xy _ => by
    split_ifs
    · exact jointQ_nonneg hf P hP0 xy.1 xy.2
    · exact le_rfl

lemma unionDist_sum_one {f : ℝ → ℝ} {n : ℕ} (P : (Fin n → Bool) → ℝ) :
    ∑ z : Fin n → Bool, unionDist f P z = 1 := by
  unfold unionDist
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact jointQ_sum_one P

lemma unionDist_supp {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ f u ∧ f u ≤ u * (1 - u))
    {n : ℕ} (P : (Fin n → Bool) → ℝ) (S : Finset (Fin n → Bool))
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (hsupp : ∀ x, x ∉ S → P x = 0)
    (hclosed : ∀ x ∈ S, ∀ y ∈ S, bitOr x y ∈ S)
    {z : Fin n → Bool} (hz : z ∉ S) :
    unionDist f P z = 0 := by
  unfold unionDist
  refine Finset.sum_eq_zero fun xy _ => ?_
  split_ifs with hor
  · by_cases hx : xy.1 ∈ S
    · by_cases hy : xy.2 ∈ S
      · exfalso; exact hz (hor ▸ hclosed xy.1 hx xy.2 hy)
      · unfold jointQ
        rw [Finset.sum_eq_zero (fun w _ => by rw [chainP_zero_of_P_zero' hf P hP0 hP1 w xy.2 (hsupp _ hy), mul_zero]),
          mul_zero]
    · unfold jointQ
      rw [Finset.sum_eq_zero (fun w _ => by rw [chainP_zero_of_P_zero' hf P hP0 hP1 w xy.1 (hsupp _ hx), zero_mul]),
        mul_zero]
  · rfl

/-- One-step entropy chain-rule lower bound for `unionDist f P`. -/
lemma unionDist_step_ge {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ f u ∧ f u ≤ u * (1 - u))
    {n : ℕ} (P : (Fin (n + 1) → Bool) → ℝ) (hP0 : ∀ x, 0 ≤ P x) :
    discEnt (unionDist f (prefixDist P)) +
      ∑ xy' : (Fin n → Bool) × (Fin n → Bool),
        jointQ f (prefixDist P) xy'.1 xy'.2 *
          binEnt (condFalse P xy'.1 * condFalse P xy'.2 +
            f (condFalse P xy'.1) * f (condFalse P xy'.2)) ≤
      discEnt (unionDist f P) := by
  -- Express unionDist f P on (Fin n → Bool) × Bool via snocEquiv
  let U : (Fin n → Bool) × Bool → ℝ := fun p => unionDist f P (snocEquiv n p)
  have hU_ent : discEnt U = discEnt (unionDist f P) := discEnt_equiv (snocEquiv n) (unionDist f P)
  have hU0 : ∀ p, 0 ≤ U p := fun p => unionDist_nonneg hf P hP0 _
  -- Joint distribution M on ((Fin n → Bool) × (Fin n → Bool)) × Bool representing ((X', Y'), Z_n)
  let M : ((Fin n → Bool) × (Fin n → Bool)) × Bool → ℝ := fun p =>
    match p.2 with
    | false => jointQ f P (Fin.snoc p.1.1 false) (Fin.snoc p.1.2 false)
    | true  => jointQ f P (Fin.snoc p.1.1 false) (Fin.snoc p.1.2 true) +
               jointQ f P (Fin.snoc p.1.1 true) (Fin.snoc p.1.2 false) +
               jointQ f P (Fin.snoc p.1.1 true) (Fin.snoc p.1.2 true)
  have hM0 : ∀ p, 0 ≤ M p := fun p => by
    rcases p with ⟨⟨x', y'⟩, bz⟩
    cases bz
    · exact jointQ_nonneg hf P hP0 _ _
    · exact add_nonneg (add_nonneg (jointQ_nonneg hf P hP0 _ _) (jointQ_nonneg hf P hP0 _ _))
        (jointQ_nonneg hf P hP0 _ _)
  -- Marginal of M over Bool is jointQ f (prefixDist P)
  have hM_marg : ∀ xy' : (Fin n → Bool) × (Fin n → Bool),
      ∑ bz : Bool, M (xy', bz) = jointQ f (prefixDist P) xy'.1 xy'.2 := fun ⟨x', y'⟩ => by
    rw [Fintype.sum_bool]
    dsimp [M]
    simp only [jointQ_succ]
    have hsum : (stepT f false (condFalse P x') false * stepT f false (condFalse P y') false +
          stepT f true (condFalse P x') false * stepT f true (condFalse P y') false) / 2 +
        ((stepT f false (condFalse P x') false * stepT f false (condFalse P y') true +
          stepT f true (condFalse P x') false * stepT f true (condFalse P y') true) / 2 +
        (stepT f false (condFalse P x') true * stepT f false (condFalse P y') false +
          stepT f true (condFalse P x') true * stepT f true (condFalse P y') false) / 2 +
        (stepT f false (condFalse P x') true * stepT f false (condFalse P y') true +
          stepT f true (condFalse P x') true * stepT f true (condFalse P y') true) / 2) = 1 := by
      have hf1 := stepT_sum_bx (f := f) false (condFalse P x')
      have hf2 := stepT_sum_bx (f := f) false (condFalse P y')
      have ht1 := stepT_sum_bx (f := f) true (condFalse P x')
      have ht2 := stepT_sum_bx (f := f) true (condFalse P y')
      nlinarith only [hf1, hf2, ht1, ht2]
    have hfac : jointQ f (prefixDist P) x' y' *
          ((stepT f false (condFalse P x') false * stepT f false (condFalse P y') true +
            stepT f true (condFalse P x') false * stepT f true (condFalse P y') true) / 2) +
        jointQ f (prefixDist P) x' y' *
          ((stepT f false (condFalse P x') true * stepT f false (condFalse P y') false +
            stepT f true (condFalse P x') true * stepT f true (condFalse P y') false) / 2) +
        jointQ f (prefixDist P) x' y' *
          ((stepT f false (condFalse P x') true * stepT f false (condFalse P y') true +
            stepT f true (condFalse P x') true * stepT f true (condFalse P y') true) / 2) +
        jointQ f (prefixDist P) x' y' *
          ((stepT f false (condFalse P x') false * stepT f false (condFalse P y') false +
            stepT f true (condFalse P x') false * stepT f true (condFalse P y') false) / 2) =
        jointQ f (prefixDist P) x' y' *
          ((stepT f false (condFalse P x') false * stepT f false (condFalse P y') false +
            stepT f true (condFalse P x') false * stepT f true (condFalse P y') false) / 2 +
          ((stepT f false (condFalse P x') false * stepT f false (condFalse P y') true +
            stepT f true (condFalse P x') false * stepT f true (condFalse P y') true) / 2 +
          (stepT f false (condFalse P x') true * stepT f false (condFalse P y') false +
            stepT f true (condFalse P x') true * stepT f true (condFalse P y') false) / 2 +
          (stepT f false (condFalse P x') true * stepT f false (condFalse P y') true +
            stepT f true (condFalse P x') true * stepT f true (condFalse P y') true) / 2)) := by ring
    rw [hfac, hsum, mul_one]
  -- Pushforward of M along g(x', y') = bitOr x' y' equals U
  have hM_push : ∀ cb : (Fin n → Bool) × Bool,
      ∑ xy' ∈ Finset.univ.filter (fun xy' : (Fin n → Bool) × (Fin n → Bool) => bitOr xy'.1 xy'.2 = cb.1),
        M (xy', cb.2) = U cb := fun ⟨z', bz⟩ => by
    dsimp [U, unionDist, snocEquiv]
    -- Reindex sum over (Fin (n+1) → Bool) × (Fin (n+1) → Bool) via snocEquiv × snocEquiv
    let e2 : ((Fin n → Bool) × (Fin n → Bool)) × (Bool × Bool) ≃
        (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) :=
      { toFun := fun p => (Fin.snoc p.1.1 p.2.1, Fin.snoc p.1.2 p.2.2)
        invFun := fun q => ((Fin.init q.1, Fin.init q.2), (q.1 (Fin.last n), q.2 (Fin.last n)))
        left_inv := fun ⟨⟨x', y'⟩, ⟨bx, by_⟩⟩ => by
          ext i <;> simp [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun ⟨x, y⟩ => by
          ext i <;> simp [Fin.snoc_init_self] }
    rw [← Fintype.sum_equiv e2
      (fun p => if bitOr (e2 p).1 (e2 p).2 = Fin.snoc z' bz then jointQ f P (e2 p).1 (e2 p).2 else 0)
      _ (fun _ => rfl), Fintype.sum_prod_type]
    have hbit_eq : ∀ (x' y' : Fin n → Bool) (bx by_ : Bool),
        (bitOr (Fin.snoc x' bx) (Fin.snoc y' by_) = Fin.snoc z' bz) ↔
          (bitOr x' y' = z' ∧ (bx || by_) = bz) := fun x' y' bx by_ => by
      constructor
      · intro h
        constructor
        · ext i
          have hi := congr_fun h (Fin.castSucc i)
          simpa [bitOr, Fin.snoc_castSucc] using hi
        · have hl := congr_fun h (Fin.last n)
          simpa [bitOr, Fin.snoc_last] using hl
      · rintro ⟨h1, h2⟩
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [bitOr, Fin.snoc_last] using h2
        · have hj := congr_fun h1 j
          simpa [bitOr, Fin.snoc_castSucc] using hj
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun xy' _ => ?_
    dsimp [e2]
    simp only [hbit_eq, Fintype.sum_prod_type, Fintype.sum_bool]
    by_cases hor : bitOr xy'.1 xy'.2 = z'
    · cases bz
      · simp [hor, M]
      · simp [hor, M]; ring
    · simp [hor]
  -- Marginal of U over Bool is unionDist f (prefixDist P)
  have hU_marg : ∀ z' : Fin n → Bool, ∑ bz : Bool, U (z', bz) = unionDist f (prefixDist P) z' := fun z' => by
    calc ∑ bz : Bool, U (z', bz)
        = ∑ bz : Bool, ∑ xy' ∈ Finset.univ.filter (fun xy' : (Fin n → Bool) × (Fin n → Bool) => bitOr xy'.1 xy'.2 = z'),
            M (xy', bz) := Finset.sum_congr rfl fun bz _ => (hM_push (z', bz)).symm
      _ = ∑ xy' ∈ Finset.univ.filter (fun xy' : (Fin n → Bool) × (Fin n → Bool) => bitOr xy'.1 xy'.2 = z'),
            ∑ bz : Bool, M (xy', bz) := Finset.sum_comm
      _ = ∑ xy' ∈ Finset.univ.filter (fun xy' : (Fin n → Bool) × (Fin n → Bool) => bitOr xy'.1 xy'.2 = z'),
            jointQ f (prefixDist P) xy'.1 xy'.2 := Finset.sum_congr rfl fun xy' _ => hM_marg xy'
      _ = unionDist f (prefixDist P) z' := by unfold unionDist; rw [Finset.sum_filter]
  -- Apply chain rule to U and conditioning inequality to M
  have hchain := discEnt_chain_rule U hU0
  dsimp only at hchain
  have hcond := discEnt_cond_le M (fun xy' => bitOr xy'.1 xy'.2) hM0
  dsimp only at hcond
  -- Simplify RHS of hcond to match the conditional term of hchain!
  have hrhs_eq : ∑ z' : Fin n → Bool,
      (∑ bz, ∑ xy' ∈ Finset.univ.filter (fun xy' : (Fin n → Bool) × (Fin n → Bool) => bitOr xy'.1 xy'.2 = z'), M (xy', bz)) *
        discEnt (fun bz => if (∑ bz', ∑ xy' ∈ Finset.univ.filter (fun xy' => bitOr xy'.1 xy'.2 = z'), M (xy', bz')) = 0
          then 0 else (∑ xy' ∈ Finset.univ.filter (fun xy' => bitOr xy'.1 xy'.2 = z'), M (xy', bz)) /
            (∑ bz', ∑ xy' ∈ Finset.univ.filter (fun xy' => bitOr xy'.1 xy'.2 = z'), M (xy', bz'))) =
      ∑ z' : Fin n → Bool, (∑ bz, U (z', bz)) *
        discEnt (fun bz => if (∑ bz', U (z', bz')) = 0 then 0 else U (z', bz) / (∑ bz', U (z', bz'))) := by
    refine Finset.sum_congr rfl fun z' _ => ?_
    have hpt : ∀ bz, ∑ xy' ∈ Finset.univ.filter (fun xy' : (Fin n → Bool) × (Fin n → Bool) => bitOr xy'.1 xy'.2 = z'),
        M (xy', bz) = U (z', bz) := fun bz => hM_push (z', bz)
    simp_rw [hpt]
  -- Simplify LHS of hcond to ∑ jointQ * binEnt(u*v + f u * f v)
  have hlhs_eq : ∑ xy' : (Fin n → Bool) × (Fin n → Bool),
      (∑ bz, M (xy', bz)) *
        discEnt (fun bz => if (∑ bz', M (xy', bz')) = 0 then 0 else M (xy', bz) / (∑ bz', M (xy', bz'))) =
      ∑ xy' : (Fin n → Bool) × (Fin n → Bool),
        jointQ f (prefixDist P) xy'.1 xy'.2 *
          binEnt (condFalse P xy'.1 * condFalse P xy'.2 + f (condFalse P xy'.1) * f (condFalse P xy'.2)) := by
    refine Finset.sum_congr rfl fun xy' _ => ?_
    rw [hM_marg xy']
    by_cases hq : jointQ f (prefixDist P) xy'.1 xy'.2 = 0
    · simp [hq]
    · congr 1
      rw [discEnt_bool]
      · simp only [if_neg hq]
        have hm0 : M (xy', false) = jointQ f (prefixDist P) xy'.1 xy'.2 *
            (condFalse P xy'.1 * condFalse P xy'.2 + f (condFalse P xy'.1) * f (condFalse P xy'.2)) := by
          dsimp [M]; rw [jointQ_succ]
          congr 1; simp [stepT]; ring
        rw [hm0, mul_div_cancel_left₀ _ hq]
      · simp only [if_neg hq]
        have hsum : M (xy', false) + M (xy', true) = jointQ f (prefixDist P) xy'.1 xy'.2 := by
          have := hM_marg xy'; rw [Fintype.sum_bool, add_comm] at this; exact this
        rw [← add_div, hsum, div_self hq]
  have hmarg_ent : discEnt (fun z' => ∑ bz, U (z', bz)) = discEnt (unionDist f (prefixDist P)) := by
    unfold discEnt; refine Finset.sum_congr rfl fun z' _ => by dsimp only; rw [hU_marg z']
  rw [← hU_ent, hchain, hmarg_ent, ← hrhs_eq]
  linarith [hcond, hlhs_eq]

/-- Cauchy–Schwarz over latent sign vector `w : Fin n → Bool` for the cubic coupling. -/
lemma jointQ_cauchy_schwarz {f : ℝ → ℝ} (_hf : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ f u ∧ f u ≤ u * (1 - u))
    {n : ℕ} (P : (Fin n → Bool) → ℝ) (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (a : (Fin n → Bool) → ℝ) (_ha0 : ∀ x, 0 ≤ a x) :
    ∑ xy : (Fin n → Bool) × (Fin n → Bool), P xy.1 * P xy.2 * (a xy.1 * a xy.2) ≤
      ∑ xy : (Fin n → Bool) × (Fin n → Bool), jointQ f P xy.1 xy.2 * (a xy.1 * a xy.2) := by
  let S_w : (Fin n → Bool) → ℝ := fun w => ∑ x : Fin n → Bool, chainP f P w x * a x
  have hrhs : ∑ xy : (Fin n → Bool) × (Fin n → Bool), jointQ f P xy.1 xy.2 * (a xy.1 * a xy.2) =
      (1 / (2 : ℝ) ^ n) * ∑ w : Fin n → Bool, (S_w w) ^ 2 := by
    unfold jointQ
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x y : Fin n → Bool,
        ((1 / (2 : ℝ) ^ n) * ∑ w : Fin n → Bool, chainP f P w x * chainP f P w y) * (a x * a y) =
        (1 / (2 : ℝ) ^ n) * ∑ w : Fin n → Bool, (chainP f P w x * a x) * (chainP f P w y * a y) := fun x y => by
      rw [mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun w _ => by ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    calc ∑ x, ∑ y, ∑ w, (chainP f P w x * a x) * (chainP f P w y * a y)
        = ∑ x, ∑ w, ∑ y, (chainP f P w x * a x) * (chainP f P w y * a y) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ w, ∑ x, ∑ y, (chainP f P w x * a x) * (chainP f P w y * a y) := Finset.sum_comm
      _ = ∑ w, (S_w w) ^ 2 := Finset.sum_congr rfl fun w _ => by
          simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]; rfl
  have hlhs : ∑ xy : (Fin n → Bool) × (Fin n → Bool), P xy.1 * P xy.2 * (a xy.1 * a xy.2) =
      ((1 / (2 : ℝ) ^ n) * ∑ w : Fin n → Bool, S_w w) ^ 2 := by
    have havg : (1 / (2 : ℝ) ^ n) * ∑ w : Fin n → Bool, S_w w = ∑ x : Fin n → Bool, P x * a x := by
      dsimp [S_w]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul, ← mul_assoc, chainP_avg P hP0 hP1 x]
    rw [havg, sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hrhs, hlhs]
  -- Variance nonnegativity: (1/N) ∑ S_w^2 - ((1/N) ∑ S_w)^2 = (1/N) ∑ (S_w - μ)^2 ≥ 0
  let μ := (1 / (2 : ℝ) ^ n) * ∑ w : Fin n → Bool, S_w w
  have hvar : 0 ≤ (1 / (2 : ℝ) ^ n) * ∑ w : Fin n → Bool, (S_w w - μ) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hexp : (1 / (2 : ℝ) ^ n) * ∑ w : Fin n → Bool, (S_w w - μ) ^ 2 =
      (1 / (2 : ℝ) ^ n) * (∑ w : Fin n → Bool, (S_w w) ^ 2) - μ ^ 2 := by
    have hcard : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
      simp
    have h1 : ∑ w : Fin n → Bool, (S_w w - μ) ^ 2 =
        (∑ w, (S_w w) ^ 2) - 2 * μ * (∑ w, S_w w) + ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) * μ ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hmid : ∑ w : Fin n → Bool, 2 * S_w w * μ = 2 * μ * ∑ w : Fin n → Bool, S_w w := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hmid]
    rw [h1, hcard]
    have hsum_eq : ∑ w : Fin n → Bool, S_w w = (2 : ℝ) ^ n * μ := by
      dsimp [μ]; field_simp
    rw [hsum_eq]; field_simp; ring
  linarith

/-- Main inductive mixed-coupling entropy inequality on `Fin n → Bool`. -/
lemma mixed_entropy_induction : ∀ {n : ℕ} (P : (Fin n → Bool) → ℝ) (p : ℝ),
    (∀ x, 0 ≤ P x) → (∑ x, P x = 1) →
    (∀ i : Fin n, ∑ x : Fin n → Bool, (if x i = true then P x else 0) ≤ p) →
    (16201 / 10000) * (1 - p) * discEnt P ≤
      (41 / 50) * discEnt (unionDist (fun _ => 0) P) + (9 / 50) * discEnt (unionDist fCub P) := by
  intro n
  induction n with
  | zero =>
    intro P p _ hP1 _
    have hP_one : ∀ x : Fin 0 → Bool, P x = 1 := fun x => by
      have : ∑ y : Fin 0 → Bool, P y = P x :=
        Fintype.sum_eq_single x fun y hy => absurd (Subsingleton.elim y x) hy
      linarith
    have hent0 : discEnt P = 0 := by
      unfold discEnt; simp [hP_one, eta_one]
    have hu0 : ∀ f, discEnt (unionDist f P) = 0 := fun f => by
      have hu_one : ∀ z : Fin 0 → Bool, unionDist f P z = 1 := fun z => by
        have := unionDist_sum_one (f := f) P
        have hs : ∑ w : Fin 0 → Bool, unionDist f P w = unionDist f P z :=
          Fintype.sum_eq_single z fun w hw => absurd (Subsingleton.elim w z) hw
        linarith
      unfold discEnt; simp [hu_one, eta_one]
    rw [hent0, hu0, hu0]; norm_num
  | succ m ih =>
    intro P p hP0 hP1 hp_bound
    have hf0 : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ u * (1 - u) := fun u hu0 hu1 =>
      ⟨le_rfl, mul_nonneg hu0 (by linarith)⟩
    have hfc : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ fCub u ∧ fCub u ≤ u * (1 - u) := fun u hu0 hu1 =>
      ⟨fCub_nonneg hu0 hu1, fCub_le_mul hu0 hu1⟩
    -- Prefix bound on P' = prefixDist P
    have hp_pref : ∀ i : Fin m, ∑ x' : Fin m → Bool, (if x' i = true then prefixDist P x' else 0) ≤ p := fun i => by
      have heq : ∑ x' : Fin m → Bool, (if x' i = true then prefixDist P x' else 0) =
          ∑ x : Fin (m + 1) → Bool, (if x (Fin.castSucc i) = true then P x else 0) := by
        rw [← Fintype.sum_equiv (snocEquiv m)
            (fun q => if (snocEquiv m q) (Fin.castSucc i) = true then P (snocEquiv m q) else 0)
            _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x' _ => ?_
        simp only [snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fintype.sum_bool, prefixDist]
        split_ifs <;> ring
      rw [heq]; exact hp_bound (Fin.castSucc i)
    have hIH := ih (prefixDist P) p (prefixDist_nonneg hP0) (sum_prefixDist hP1) hp_pref
    -- Step inequalities for f = 0 and f = fCub
    have hstep0 := unionDist_step_ge hf0 P hP0
    have hstepC := unionDist_step_ge hfc P hP0
    -- Rewrite f = 0 step using jointQ 0 = P' × P'
    have hstep0_eq : ∑ xy' : (Fin m → Bool) × (Fin m → Bool),
        jointQ (fun _ => 0) (prefixDist P) xy'.1 xy'.2 *
          binEnt (condFalse P xy'.1 * condFalse P xy'.2 + 0 * 0) =
        ∑ xy' : (Fin m → Bool) × (Fin m → Bool),
          prefixDist P xy'.1 * prefixDist P xy'.2 * binEnt (condFalse P xy'.1 * condFalse P xy'.2) := by
      refine Finset.sum_congr rfl fun xy' _ => by
        rw [jointQ_zero_indep (prefixDist P) (prefixDist_nonneg hP0) (sum_prefixDist hP1), mul_zero, add_zero]
    -- Lower bound f = fCub step using ineq1_log_supermod + Cauchy-Schwarz
    let a : (Fin m → Bool) → ℝ := fun x' => Real.sqrt (binEnt (Kcub (condFalse P x') (condFalse P x')))
    have ha0 : ∀ x', 0 ≤ a x' := fun _ => Real.sqrt_nonneg _
    have hstepC_lb : ∑ xy' : (Fin m → Bool) × (Fin m → Bool),
        prefixDist P xy'.1 * prefixDist P xy'.2 *
          Real.sqrt (binEnt (Kcub (condFalse P xy'.1) (condFalse P xy'.1)) *
            binEnt (Kcub (condFalse P xy'.2) (condFalse P xy'.2))) ≤
        ∑ xy' : (Fin m → Bool) × (Fin m → Bool),
          jointQ fCub (prefixDist P) xy'.1 xy'.2 *
            binEnt (condFalse P xy'.1 * condFalse P xy'.2 +
              fCub (condFalse P xy'.1) * fCub (condFalse P xy'.2)) := by
      have h1 : ∑ xy' : (Fin m → Bool) × (Fin m → Bool),
          prefixDist P xy'.1 * prefixDist P xy'.2 * (a xy'.1 * a xy'.2) ≤
          ∑ xy' : (Fin m → Bool) × (Fin m → Bool),
            jointQ fCub (prefixDist P) xy'.1 xy'.2 * (a xy'.1 * a xy'.2) :=
        jointQ_cauchy_schwarz hfc (prefixDist P) (prefixDist_nonneg hP0) (sum_prefixDist hP1) a ha0
      have ha_prod : ∀ x' y' : Fin m → Bool,
          a x' * a y' = Real.sqrt (binEnt (Kcub (condFalse P x') (condFalse P x')) *
            binEnt (Kcub (condFalse P y') (condFalse P y'))) := fun x' y' => by
        dsimp [a]
        have ⟨hu0, hu1⟩ := condFalse_bounds hP0 x'
        rw [← Real.sqrt_mul (binEnt_nonneg
          (by unfold Kcub; nlinarith [fCub_nonneg hu0 hu1])
          (Kcub_le_one hu0 hu1 hu0 hu1))]
      simp_rw [ha_prod] at h1
      refine le_trans h1 (Finset.sum_le_sum fun xy' _ => ?_)
      have ⟨hu0, hu1⟩ := condFalse_bounds hP0 xy'.1
      have ⟨hv0, hv1⟩ := condFalse_bounds hP0 xy'.2
      exact mul_le_mul_of_nonneg_left (ineq1_log_supermod hu0 hu1 hv0 hv1)
        (jointQ_nonneg hfc (prefixDist P) (prefixDist_nonneg hP0) _ _)
    -- Apply pointwise ineq2_mixed to the (41/50, 9/50) combination!
    have hstep_comb :
        (16201 / 20000) * ∑ xy' : (Fin m → Bool) × (Fin m → Bool),
          prefixDist P xy'.1 * prefixDist P xy'.2 *
            (condFalse P xy'.2 * binEnt (condFalse P xy'.1) +
              condFalse P xy'.1 * binEnt (condFalse P xy'.2)) ≤
        (41 / 50) * (∑ xy' : (Fin m → Bool) × (Fin m → Bool),
          prefixDist P xy'.1 * prefixDist P xy'.2 * binEnt (condFalse P xy'.1 * condFalse P xy'.2)) +
        (9 / 50) * (∑ xy' : (Fin m → Bool) × (Fin m → Bool),
          prefixDist P xy'.1 * prefixDist P xy'.2 *
            Real.sqrt (binEnt (Kcub (condFalse P xy'.1) (condFalse P xy'.1)) *
              binEnt (Kcub (condFalse P xy'.2) (condFalse P xy'.2)))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun xy' _ => ?_
      have ⟨hu0, hu1⟩ := condFalse_bounds hP0 xy'.1
      have ⟨hv0, hv1⟩ := condFalse_bounds hP0 xy'.2
      have hpt := ineq2_mixed hu0 hu1 hv0 hv1
      have hw : 0 ≤ prefixDist P xy'.1 * prefixDist P xy'.2 :=
        mul_nonneg (prefixDist_nonneg hP0 _) (prefixDist_nonneg hP0 _)
      nlinarith only [hpt, hw]
    -- Factor the LHS double sum into 2 * P(X_m = false) * H(X_m | X_{<m})
    have hlast_false : 1 - p ≤ ∑ y' : Fin m → Bool, prefixDist P y' * condFalse P y' := by
      have htrue_sum : ∑ y' : Fin m → Bool, P (Fin.snoc y' true) ≤ p := by
        have heq : ∑ y' : Fin m → Bool, P (Fin.snoc y' true) =
            ∑ x : Fin (m + 1) → Bool, (if x (Fin.last m) = true then P x else 0) := by
          rw [← Fintype.sum_equiv (snocEquiv m)
              (fun q => if (snocEquiv m q) (Fin.last m) = true then P (snocEquiv m q) else 0)
              _ (fun _ => rfl), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y' _ => by simp [snocEquiv]
        rw [heq]; exact hp_bound (Fin.last m)
      have hfalse_eq : ∑ y' : Fin m → Bool, prefixDist P y' * condFalse P y' =
          ∑ y' : Fin m → Bool, P (Fin.snoc y' false) := by
        refine Finset.sum_congr rfl fun y' _ => ?_
        unfold condFalse
        split_ifs with hp
        · unfold prefixDist at hp; linarith [hP0 (Fin.snoc y' false), hP0 (Fin.snoc y' true)]
        · exact mul_div_cancel₀ _ hp
      have htot : (∑ y' : Fin m → Bool, P (Fin.snoc y' false)) +
          (∑ y' : Fin m → Bool, P (Fin.snoc y' true)) = 1 := by
        rw [← Finset.sum_add_distrib]; exact sum_prefixDist hP1
      linarith
    have hcond_ent_nonneg : 0 ≤ ∑ x' : Fin m → Bool, prefixDist P x' * binEnt (condFalse P x') :=
      Finset.sum_nonneg fun x' _ => mul_nonneg (prefixDist_nonneg hP0 x')
        (binEnt_nonneg (condFalse_bounds hP0 x').1 (condFalse_bounds hP0 x').2)
    have hfactor : ∑ xy' : (Fin m → Bool) × (Fin m → Bool),
        prefixDist P xy'.1 * prefixDist P xy'.2 *
          (condFalse P xy'.2 * binEnt (condFalse P xy'.1) +
            condFalse P xy'.1 * binEnt (condFalse P xy'.2)) =
        2 * (∑ y' : Fin m → Bool, prefixDist P y' * condFalse P y') *
          (∑ x' : Fin m → Bool, prefixDist P x' * binEnt (condFalse P x')) := by
      rw [Fintype.sum_prod_type]
      have hsplit : ∀ x' : Fin m → Bool,
          ∑ y' : Fin m → Bool, prefixDist P x' * prefixDist P y' *
            (condFalse P y' * binEnt (condFalse P x') + condFalse P x' * binEnt (condFalse P y')) =
          (prefixDist P x' * binEnt (condFalse P x')) * (∑ y', prefixDist P y' * condFalse P y') +
            (prefixDist P x' * condFalse P x') * (∑ y', prefixDist P y' * binEnt (condFalse P y')) := fun x' => by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y' _ => by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    -- Chain rule for P: discEnt P = discEnt (prefixDist P) + ∑ prefixDist P x' * binEnt (condFalse P x')
    have hP_chain : discEnt P =
        discEnt (prefixDist P) + ∑ x' : Fin m → Bool, prefixDist P x' * binEnt (condFalse P x') := by
      let P2 : (Fin m → Bool) × Bool → ℝ := fun q => P (snocEquiv m q)
      have h1 := discEnt_chain_rule P2 (fun q => hP0 _)
      dsimp only at h1
      rw [← discEnt_equiv (snocEquiv m) P, h1]
      have hmarg : ∀ x', ∑ b : Bool, P2 (x', b) = prefixDist P x' := fun x' => by
        rw [Fintype.sum_bool]; dsimp [P2, snocEquiv, prefixDist]; ring
      simp_rw [hmarg]
      congr 1
      refine Finset.sum_congr rfl fun x' _ => ?_
      by_cases hp : prefixDist P x' = 0
      · simp [hp]
      · congr 1
        rw [discEnt_bool]
        · simp [P2, snocEquiv, condFalse, hp]
        · simp only [if_neg hp, P2, snocEquiv]
          rw [← add_div]; unfold prefixDist at hp ⊢; exact div_self hp
    rw [hP_chain]
    have hcond_lb : (16201 / 10000) * (1 - p) * (∑ x', prefixDist P x' * binEnt (condFalse P x')) ≤
        (16201 / 20000) * (2 * (∑ y', prefixDist P y' * condFalse P y') *
          (∑ x', prefixDist P x' * binEnt (condFalse P x'))) := by
      have := mul_le_mul_of_nonneg_right hlast_false hcond_ent_nonneg
      linarith
    linarith [hIH, hstep0, hstepC, hstep0_eq, hstepC_lb, hstep_comb, hfactor, hcond_lb]

/-- Every union-closed family `A ≠ {∅}` of finite subsets of `ℕ` contains an element belonging
to at least a `6201 / 16201` fraction of its sets. -/
theorem union_closed_ge_6201_div_16201 (A : Finset (Finset ℕ)) (hne : A ≠ {∅})
    (hclosed : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) :
    ∃ i : ℕ, (6201 / 16201 : ℝ) * (A.card : ℝ) ≤ ((A.filter (fun x => i ∈ x)).card : ℝ) := by
  by_cases hA0 : A.card = 0
  · refine ⟨0, ?_⟩; simp [hA0]
  by_cases hA1 : A.card = 1
  · obtain ⟨X, rfl⟩ := Finset.card_eq_one.mp hA1
    have hXne : X ≠ ∅ := fun h => hne (by simp [h])
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hXne
    refine ⟨i, ?_⟩
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    have hfilt : ({X} : Finset (Finset ℕ)).filter (fun x => i ∈ x) = {X} := by
      simp [hi]
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
    norm_num
  have hA2 : 2 ≤ A.card := by omega
  -- Embed A into Fin n → Bool via the ground set U = ⋃ A
  let U : Finset ℕ := A.biUnion id
  let n : ℕ := U.card
  let e : U ≃ Fin n := U.equivFin
  let enc : Finset ℕ → (Fin n → Bool) := fun X j => decide ((e.symm j : ℕ) ∈ X)
  have henc_inj : Set.InjOn enc (A : Set (Finset ℕ)) := fun X hX Y hY hXY => by
    ext a
    constructor
    · intro ha
      have haU : a ∈ U := Finset.mem_biUnion.mpr ⟨X, hX, ha⟩
      have hj := congr_fun hXY (e ⟨a, haU⟩)
      simp only [enc, Equiv.symm_apply_apply, decide_eq_decide] at hj
      exact hj.mp ha
    · intro ha
      have haU : a ∈ U := Finset.mem_biUnion.mpr ⟨Y, hY, ha⟩
      have hj := congr_fun hXY (e ⟨a, haU⟩)
      simp only [enc, Equiv.symm_apply_apply, decide_eq_decide] at hj
      exact hj.mpr ha
  let S : Finset (Fin n → Bool) := A.image enc
  have hScard : S.card = A.card := Finset.card_image_of_injOn henc_inj
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSclosed : ∀ x ∈ S, ∀ y ∈ S, bitOr x y ∈ S := by
    intro x hx y hy
    obtain ⟨X, hXA, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨Y, hYA, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨X ∪ Y, hclosed X hXA Y hYA, ?_⟩
    ext j; simp [enc, bitOr]
  -- If no element reaches 6201/16201, every coordinate has frequency < 6201/16201
  by_contra hnone
  push Not at hnone
  have hU_pos : 0 < n := by
    by_contra hn0
    simp only [not_lt, Nat.le_zero] at hn0
    have hS_le : S.card ≤ 1 := by
      have : S.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ S
      simp [hn0] at this
      exact this
    omega
  let P : (Fin n → Bool) → ℝ := fun x => if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0
  have hP0 : ∀ x, 0 ≤ P x := fun x => by dsimp [P]; split_ifs <;> positivity
  have hP1 : ∑ x, P x = 1 := by
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    dsimp [P]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by simp [hx])]
    rw [Finset.sum_congr rfl (fun x hx => if_pos hx), Finset.sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt hcard_pos)
  have hP_supp : ∀ x, x ∉ S → P x = 0 := fun x hx => by simp [P, hx]
  have hfreq : ∀ j : Fin n,
      ∑ x : Fin n → Bool, (if x j = true then P x else 0) < 6201 / 16201 := fun j => by
    have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (by omega)
    let a0 : ℕ := (e.symm j : ℕ)
    have hfilt_eq : (S.filter (fun x => x j = true)).card = (A.filter (fun X => a0 ∈ X)).card := by
      have himg : S.filter (fun x => x j = true) = (A.filter (fun X => a0 ∈ X)).image enc := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨X, hXA, rfl⟩, hx⟩
          exact ⟨X, ⟨hXA, by simpa [enc, a0] using hx⟩, rfl⟩
        · rintro ⟨X, ⟨hXA, ha0⟩, rfl⟩
          exact ⟨⟨X, hXA, rfl⟩, by simpa [enc, a0] using ha0⟩
      rw [himg]
      exact Finset.card_image_of_injOn (henc_inj.mono (by intro X hX; exact (Finset.mem_filter.mp hX).1))
    have hsum_eq : ∑ x : Fin n → Bool, (if x j = true then P x else 0) =
        ((S.filter (fun x => x j = true)).card : ℝ) / (S.card : ℝ) := by
      dsimp [P]
      have h1 : ∀ x : Fin n → Bool,
          (if x j = true then (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) else 0) =
          if x ∈ S.filter (fun y => y j = true) then (1 : ℝ) / (S.card : ℝ) else 0 := fun x => by
        by_cases hx : x ∈ S <;> by_cases hxj : x j = true <;> simp [hx, hxj]
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum_eq, hfilt_eq, hScard, div_lt_iff₀ hcard_pos]
    exact hnone a0
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hU_pos⟩, Finset.mem_univ _⟩
  let p : ℝ := (Finset.univ : Finset (Fin n)).sup' hfin_ne
    (fun j => ∑ x : Fin n → Bool, (if x j = true then P x else 0))
  have hp_lt : p < 6201 / 16201 := by
    dsimp [p]
    rw [Finset.sup'_lt_iff]
    exact fun j _ => hfreq j
  have hp_le : ∀ j : Fin n, ∑ x : Fin n → Bool, (if x j = true then P x else 0) ≤ p := fun j =>
    Finset.le_sup' (fun j => ∑ x : Fin n → Bool, (if x j = true then P x else 0)) (Finset.mem_univ j)
  have hmain := mixed_entropy_induction P p hP0 hP1 hp_le
  have hf0 : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ u * (1 - u) := fun u hu0 hu1 =>
    ⟨le_rfl, mul_nonneg hu0 (by linarith)⟩
  have hfc : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ fCub u ∧ fCub u ≤ u * (1 - u) := fun u hu0 hu1 =>
    ⟨fCub_nonneg hu0 hu1, fCub_le_mul hu0 hu1⟩
  have hU0_le : discEnt (unionDist (fun _ => 0) P) ≤ Real.log (S.card : ℝ) :=
    discEnt_le_log_card _ S hSne (unionDist_nonneg hf0 P hP0) (unionDist_sum_one P)
      (fun z hz => unionDist_supp hf0 P S hP0 hP1 hP_supp hSclosed hz)
  have hUC_le : discEnt (unionDist fCub P) ≤ Real.log (S.card : ℝ) :=
    discEnt_le_log_card _ S hSne (unionDist_nonneg hfc P hP0) (unionDist_sum_one P)
      (fun z hz => unionDist_supp hfc P S hP0 hP1 hP_supp hSclosed hz)
  have hP_ent : discEnt P = Real.log (S.card : ℝ) := discEnt_uniform S hSne
  have hlog_pos : 0 < Real.log (S.card : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (show 2 ≤ S.card by omega)
    linarith
  have hcoeff : 1 < (16201 / 10000) * (1 - p) := by linarith only [hp_lt]
  nlinarith only [hmain, hU0_le, hUC_le, hP_ent, hlog_pos, hcoeff]

/-- The set of valid union-closed constants is bounded above by `1/2`, witnessed by `{∅, {0}}`. -/
theorem bddAbove_c6a_set :
    BddAbove {c : ℝ | ∀ (A : Finset (Finset ℕ)), A ≠ {∅} →
      (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → ∃ i, c * (A.card : ℝ) ≤ ((A.filter (fun x => i ∈ x)).card : ℝ)} := by
  refine ⟨1 / 2, fun c hc => ?_⟩
  let A : Finset (Finset ℕ) := {∅, {0}}
  have hne : A ≠ {∅} := by
    intro h
    have hmem : ({0} : Finset ℕ) ∈ A := by simp [A]
    rw [h, Finset.mem_singleton] at hmem
    exact Finset.singleton_ne_empty 0 hmem
  have hclosed : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A := by
    intro X hX Y hY
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hX hY ⊢
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp
  obtain ⟨i, hi⟩ := hc A hne hclosed
  have hcard : A.card = 2 := by
    dsimp [A]
    rw [Finset.card_pair (Finset.singleton_ne_empty 0).symm]
  have hfilt : (A.filter (fun x => i ∈ x)).card ≤ 1 := by
    have hsub : A.filter (fun x => i ∈ x) ⊆ {{0}} := by
      intro x hx
      simp only [A, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.1 with rfl | rfl
      · simp at hx
      · rfl
    exact le_trans (Finset.card_le_card hsub) (by simp)
  rw [hcard] at hi
  have hfiltR : ((A.filter (fun x => i ∈ x)).card : ℝ) ≤ 1 := by exact_mod_cast hfilt
  norm_num at hi
  linarith

/-- Main theorem resolving `Constant6a.c6a_lower_bound_improved`: $0.38272 < C_{6a}$. -/
theorem c6a_gt_038272 :
    (0.38272 : ℝ) < sSup {c : ℝ | ∀ (A : Finset (Finset ℕ)), A ≠ {∅} →
      (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → ∃ i, c * (A.card : ℝ) ≤ ((A.filter (fun x => i ∈ x)).card : ℝ)} := by
  have hmem : (6201 / 16201 : ℝ) ∈ {c : ℝ | ∀ (A : Finset (Finset ℕ)), A ≠ {∅} →
      (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → ∃ i, c * (A.card : ℝ) ≤ ((A.filter (fun x => i ∈ x)).card : ℝ)} :=
    fun A hne hclosed => union_closed_ge_6201_div_16201 A hne hclosed
  have hle := le_csSup bddAbove_c6a_set hmem
  have hlt : (0.38272 : ℝ) < 6201 / 16201 := by norm_num
  exact lt_of_lt_of_le hlt hle

end DiscreteEntropy

end UnionClosedEntropy
