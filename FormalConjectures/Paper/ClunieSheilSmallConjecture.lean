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
# The Clunie–Sheil-Small coefficient conjecture for harmonic univalent functions

Let $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ be the open unit disk. Every complex-valued
harmonic function $f$ on $\mathbb{D}$ has a canonical decomposition $f = h + \overline{g}$,
where $h$ and $g$ are holomorphic on $\mathbb{D}$ and $g(0) = 0$. The function $f$ is locally
univalent and sense-preserving if and only if its Jacobian $J_f = |h'|^2 - |g'|^2 > 0$ on
$\mathbb{D}$, i.e., $|g'(z)| < |h'(z)|$ for all $z \in \mathbb{D}$.

The class $S_H^0$ consists of all sense-preserving harmonic univalent (injective) functions
$f = h + \overline{g}$ on $\mathbb{D}$ normalized by
$$h(0) = 0, \qquad h'(0) = 1, \qquad g(0) = 0, \qquad g'(0) = 0,$$
with Taylor expansions $h(z) = z + \sum_{n=2}^{\infty} a_n z^n$ and
$g(z) = \sum_{n=2}^{\infty} b_n z^n$.

In their foundational paper [CS84], Clunie and Sheil-Small proposed the harmonic analogue of
the Bieberbach conjecture: for every $f = h + \overline{g} \in S_H^0$ and every $n \ge 2$,
$$|a_n| \le \frac{(2n + 1)(n + 1)}{6}, \qquad |b_n| \le \frac{(2n - 1)(n - 1)}{6},$$
with equality attained for every $n \ge 2$ by the harmonic Koebe function $K_H \in S_H^0$.
The conjecture has been proved for several subclasses (such as starlike, convex in one
direction, and typically real harmonic mappings), but remains open in full generality for
$S_H^0$ (even for $n = 2$).

These individual bounds are still open. The original formulation in [CS84, §7.2] also
conjectured the coefficient-difference inequality $||a_n| - |b_n|| \le n$ together with the
bound on $|b_n|$, which together imply the bound on $|a_n|$. Das [Da26] disproved the
coefficient-difference inequality by constructing a counterexample that nevertheless satisfies
both individual bounds.

*References:*
- [CS84] J. Clunie and T. Sheil-Small, *Harmonic univalent functions*, Annales Academiae
  Scientiarum Fennicae, Series A. I. Mathematica 9 (1984), 3–25,
  [doi:10.5186/aasfm.1984.0905](https://dx.doi.org/10.5186/aasfm.1984.0905).
- [Da26] S. Das, *A counterexample to the Clunie--Sheil-Small coefficient-difference conjecture
  via quasiconformal maps*, 2026, [arXiv:2610.07770](https://arxiv.org/abs/2610.07770).
- [Du04] Peter Duren, *Harmonic Mappings in the Plane*, Cambridge Tracts in Mathematics 156,
  Cambridge University Press (2004).
-/

@[expose] public section

noncomputable section

open Set Complex Metric

namespace ClunieSheilSmallConjecture

/-- The open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$. -/
def unitDisk : Set ℂ := Metric.ball (0 : ℂ) 1

/-- The class $S_H^0$ of normalized sense-preserving harmonic univalent functions
$f = h + \overline{g}$ on the open unit disk $\mathbb{D}$. -/
structure IsNormalizedHarmonicUnivalent (h g : ℂ → ℂ) : Prop where
  h_holo : DifferentiableOn ℂ h unitDisk
  g_holo : DifferentiableOn ℂ g unitDisk
  h_zero : h 0 = 0
  h_deriv_zero : deriv h 0 = 1
  g_zero : g 0 = 0
  g_deriv_zero : deriv g 0 = 0
  sense_preserving : ∀ z ∈ unitDisk, ‖deriv g z‖ < ‖deriv h z‖
  injective : Set.InjOn (fun z => h z + starRingEnd ℂ (g z)) unitDisk

/--
**The Clunie–Sheil-Small coefficient conjecture** ([CS84]; [Du04]):

For every normalized sense-preserving harmonic univalent function $f = h + \overline{g} \in S_H^0$
and every integer $n \ge 2$, the Taylor coefficients $a_n = h^{(n)}(0)/n!$ and
$b_n = g^{(n)}(0)/n!$ satisfy
$$|a_n| \le \frac{(2n + 1)(n + 1)}{6} \qquad \text{and} \qquad
  |b_n| \le \frac{(2n - 1)(n - 1)}{6}.$$
-/
@[category research open, AMS 30 31]
theorem clunie_sheil_small_conjecture {h g : ℂ → ℂ}
    (hf : IsNormalizedHarmonicUnivalent h g) {n : ℕ} (hn : 2 ≤ n) :
    ‖Complex.coeff h n‖ ≤ ((2 * (n : ℝ) + 1) * ((n : ℝ) + 1)) / 6 ∧
    ‖Complex.coeff g n‖ ≤ ((2 * (n : ℝ) - 1) * ((n : ℝ) - 1)) / 6 := by
  sorry

/-- The identity map $f(z) = z$ (with $h(z) = z$, $g(z) = 0$) belongs to $S_H^0$. -/
@[category test, AMS 30 31]
theorem id_isNormalizedHarmonicUnivalent :
    IsNormalizedHarmonicUnivalent id (fun _ => 0) where
  h_holo := differentiableOn_id
  g_holo := differentiableOn_const 0
  h_zero := rfl
  h_deriv_zero := deriv_id 0
  g_zero := rfl
  g_deriv_zero := deriv_const 0 0
  sense_preserving := by
    intro z _
    simp
  injective := by
    intro x _ y _ hxy
    simpa using hxy

/-- The identity map satisfies both Clunie–Sheil-Small bounds for every $n \ge 2$. -/
@[category test, AMS 30 31]
theorem id_satisfies_bounds {n : ℕ} (hn : 2 ≤ n) :
    ‖Complex.coeff id n‖ ≤ ((2 * (n : ℝ) + 1) * ((n : ℝ) + 1)) / 6 ∧
    ‖Complex.coeff (fun _ => 0) n‖ ≤ ((2 * (n : ℝ) - 1) * ((n : ℝ) - 1)) / 6 := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h_id_zero : iteratedDeriv n (id : ℂ → ℂ) 0 = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have h1 : deriv (id : ℂ → ℂ) = fun _ => 1 := by ext z; exact deriv_id z
    rw [h1]
    have h2 : deriv (fun _ : ℂ => (1 : ℂ)) = fun _ => 0 := by ext z; exact deriv_const z 1
    rw [h2]
    simp
  have h_g_zero : iteratedDeriv n (fun _ : ℂ => (0 : ℂ)) 0 = 0 := by
    simp
  constructor
  · simp only [Complex.coeff, h_id_zero, zero_div, norm_zero]
    nlinarith
  · simp only [Complex.coeff, h_g_zero, zero_div, norm_zero]
    nlinarith

/-- Every function in $S_H^0$ has $a_0 = 0$, $a_1 = 1$, $b_0 = 0$, and $b_1 = 0$. -/
@[category test, AMS 30 31]
theorem taylorCoeff_zero_one {h g : ℂ → ℂ} (hf : IsNormalizedHarmonicUnivalent h g) :
    Complex.coeff h 0 = 0 ∧ Complex.coeff h 1 = 1 ∧
    Complex.coeff g 0 = 0 ∧ Complex.coeff g 1 = 0 := by
  simp [Complex.coeff, iteratedDeriv_zero, iteratedDeriv_one,
    hf.h_zero, hf.h_deriv_zero, hf.g_zero, hf.g_deriv_zero]

/-- For every function in $S_H^0$, the analytic part has nonvanishing derivative on $\mathbb{D}$. -/
@[category test, AMS 30 31]
theorem deriv_h_ne_zero {h g : ℂ → ℂ} (hf : IsNormalizedHarmonicUnivalent h g)
    {z : ℂ} (hz : z ∈ unitDisk) : deriv h z ≠ 0 := by
  intro h0
  have hlt := hf.sense_preserving z hz
  rw [h0, norm_zero] at hlt
  exact not_lt_of_ge (norm_nonneg (deriv g z)) hlt

/-- The difference between the conjectured upper bounds for $|a_n|$ and $|b_n|$ equals $n$,
matching the harmonic Koebe function $K_H \in S_H^0$. -/
@[category test, AMS 30 31]
theorem koebe_bounds_diff (n : ℕ) :
    ((2 * (n : ℝ) + 1) * ((n : ℝ) + 1)) / 6 - ((2 * (n : ℝ) - 1) * ((n : ℝ) - 1)) / 6 = n := by
  ring

/-- The Clunie–Sheil-Small bounds evaluate to $(5/2, 1/2)$ at $n = 2$ and $(14/3, 5/3)$ at $n = 3$. -/
@[category test, AMS 30 31]
theorem koebe_bounds_small :
    ((2 * (2 : ℝ) + 1) * ((2 : ℝ) + 1)) / 6 = 5 / 2 ∧
    ((2 * (2 : ℝ) - 1) * ((2 : ℝ) - 1)) / 6 = 1 / 2 ∧
    ((2 * (3 : ℝ) + 1) * ((3 : ℝ) + 1)) / 6 = 14 / 3 ∧
    ((2 * (3 : ℝ) - 1) * ((3 : ℝ) - 1)) / 6 = 5 / 3 := by
  norm_num

end ClunieSheilSmallConjecture
