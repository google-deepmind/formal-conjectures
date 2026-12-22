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
# The (B)-conjecture for even log-concave probability measures

Let $n \ge 1$ and let $\mu$ be an even log-concave probability measure on $\mathbb{R}^n$,
i.e., $d\mu(x) = \rho(x)\,dx$ where $\rho : \mathbb{R}^n \to [0, \infty)$ is measurable,
even ($\rho(-x) = \rho(x)$), integrates to $1$, and has $\log \rho$ concave on its
positive support $\{x : \rho(x) > 0\}$.

The **(B)-conjecture** (attributed to Banaszczyk and posed in general form by Latała [La02]
and Cordero-Erausquin, Fradelizi, and Maurey [CFM04]) asserts that for every measurable,
centrally symmetric convex set $K \subseteq \mathbb{R}^n$, the function
$$t \mapsto \mu(e^t K)$$
is log-concave on $\mathbb{R}$; equivalently, for all $s, t \in \mathbb{R}$ and
$\theta \in [0, 1]$,
$$\mu\bigl(e^{(1 - \theta) s + \theta t} K\bigr)
  \ge \mu(e^s K)^{1 - \theta} \mu(e^t K)^{\theta}.$$

Cordero-Erausquin, Fradelizi, and Maurey [CFM04] proved the conjecture for the standard
Gaussian measure in all dimensions. The general conjecture for arbitrary even log-concave
probability measures remains open in dimension $n \ge 3$.

*References:*
- [La02] Rafał Latała, *On some inequalities for Gaussian measures*, Proceedings of the
  International Congress of Mathematicians (Beijing, 2002), Vol. II, 813–822.
- [CFM04] Dario Cordero-Erausquin, Matthieu Fradelizi, and Bernard Maurey,
  *The (B) conjecture for the Gaussian measure of dilates of symmetric convex sets and
  related problems*, Journal of Functional Analysis 214 (2004), no. 2, 410–427.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Pointwise

namespace BConjecture

/-- The $n$-dimensional Euclidean space $\mathbb{R}^n$. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The Lebesgue-density measure $d\mu = \rho\,dx$ on $\mathbb{R}^n$. -/
def densityMeasure {n : ℕ} (ρ : Space n → ℝ) : Measure (Space n) :=
  volume.withDensity (fun x => ENNReal.ofReal (ρ x))

/-- An even log-concave probability density on $\mathbb{R}^n$.
`ConcaveOn` includes convexity of the positive support $\{x \mid 0 < \rho(x)\}$. -/
structure IsEvenLogConcaveDensity {n : ℕ} (ρ : Space n → ℝ) : Prop where
  nonnegative : ∀ x, 0 ≤ ρ x
  measurable : Measurable ρ
  probability : IsProbabilityMeasure (densityMeasure ρ)
  even : ∀ x, ρ (-x) = ρ x
  log_concave : ConcaveOn ℝ {x | 0 < ρ x} (fun x => Real.log (ρ x))

/-- A set $K \subseteq \mathbb{R}^n$ is centrally symmetric if $x \in K \implies -x \in K$. -/
def IsCentrallySymmetric {n : ℕ} (K : Set (Space n)) : Prop :=
  ∀ x, x ∈ K → -x ∈ K

/-- The measure $\mu(e^t K)$ of the $e^t$-dilate of $K$ under $d\mu = \rho\,dx$. -/
def dilationMeasure {n : ℕ} (ρ : Space n → ℝ) (K : Set (Space n)) (t : ℝ) : ℝ :=
  (densityMeasure ρ).real (Real.exp t • K)

/--
**The (B)-conjecture** (Banaszczyk; Latała [La02]; Cordero-Erausquin–Fradelizi–Maurey [CFM04]):

For every $n \ge 1$, every even log-concave probability density $\rho$ on $\mathbb{R}^n$, and
every measurable, centrally symmetric convex set $K \subseteq \mathbb{R}^n$, the function
$t \mapsto \mu(e^t K)$ is log-concave on $\mathbb{R}$:
$$\mu\bigl(e^{(1 - \theta) s + \theta t} K\bigr)
  \ge \mu(e^s K)^{1 - \theta} \mu(e^t K)^{\theta}$$
for all $s, t \in \mathbb{R}$ and $\theta \in [0, 1]$.
-/
@[category research open, AMS 28 52 60]
theorem b_conjecture {n : ℕ} (hn : 1 ≤ n)
    {ρ : Space n → ℝ} (hρ : IsEvenLogConcaveDensity ρ)
    {K : Set (Space n)} (hK_meas : MeasurableSet K)
    (hK_conv : Convex ℝ K) (hK_symm : IsCentrallySymmetric K)
    {s t θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (dilationMeasure ρ K s) ^ (1 - θ) * (dilationMeasure ρ K t) ^ θ ≤
      dilationMeasure ρ K ((1 - θ) * s + θ * t) := by
  sorry

/-- The dilation measure $\mu(e^t K)$ is always nonnegative. -/
@[category test, AMS 28 52 60]
theorem dilationMeasure_nonneg {n : ℕ} (ρ : Space n → ℝ) (K : Set (Space n)) (t : ℝ) :
    0 ≤ dilationMeasure ρ K t :=
  ENNReal.toReal_nonneg

/-- The (B)-conjecture inequality holds trivially for $K = \emptyset$. -/
@[category test, AMS 28 52 60]
theorem b_conjecture_empty {n : ℕ} (ρ : Space n → ℝ)
    {s t θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (dilationMeasure ρ ∅ s) ^ (1 - θ) * (dilationMeasure ρ ∅ t) ^ θ ≤
      dilationMeasure ρ ∅ ((1 - θ) * s + θ * t) := by
  have hzero : ∀ u : ℝ, dilationMeasure ρ ∅ u = 0 := by
    intro u
    simp [dilationMeasure, Set.smul_set_empty]
  simp only [hzero]
  by_cases h0 : θ = 0
  · subst h0; norm_num
  · have hpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm h0)
    rw [Real.zero_rpow (ne_of_gt hpos), mul_zero]

/-- The (B)-conjecture inequality holds with equality for $K = \mathbb{R}^n$. -/
@[category test, AMS 28 52 60]
theorem b_conjecture_univ {n : ℕ} {ρ : Space n → ℝ} (hρ : IsEvenLogConcaveDensity ρ)
    (s t θ : ℝ) :
    (dilationMeasure ρ Set.univ s) ^ (1 - θ) * (dilationMeasure ρ Set.univ t) ^ θ =
      dilationMeasure ρ Set.univ ((1 - θ) * s + θ * t) := by
  have : IsProbabilityMeasure (densityMeasure ρ) := hρ.probability
  have huniv : ∀ u : ℝ, dilationMeasure ρ Set.univ u = 1 := by
    intro u
    have hsmul : Real.exp u • (Set.univ : Set (Space n)) = Set.univ := by
      ext x
      simp only [Set.mem_smul_set, Set.mem_univ, true_and, iff_true]
      exact ⟨(Real.exp u)⁻¹ • x, by rw [smul_smul, mul_inv_cancel₀ (Real.exp_ne_zero u), one_smul]⟩
    simp [dilationMeasure, hsmul, Measure.real]
  simp [huniv]

/-- The (B)-conjecture inequality holds with equality when $s = t$. -/
@[category test, AMS 28 52 60]
theorem b_conjecture_eq_endpoints {n : ℕ} (ρ : Space n → ℝ) (K : Set (Space n))
    (s : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (dilationMeasure ρ K s) ^ (1 - θ) * (dilationMeasure ρ K s) ^ θ =
      dilationMeasure ρ K ((1 - θ) * s + θ * s) := by
  have harg : (1 - θ) * s + θ * s = s := by ring
  rw [harg]
  have hnonneg : 0 ≤ dilationMeasure ρ K s := dilationMeasure_nonneg ρ K s
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · rw [← h0]
    by_cases hθ : θ = 0
    · subst hθ; norm_num
    · rw [Real.zero_rpow (ne_of_gt (lt_of_le_of_ne hθ0 (Ne.symm hθ))), mul_zero]
  · rw [← Real.rpow_add hpos]
    ring_nf
    exact Real.rpow_one _

/-- For the 1-dimensional uniform probability measure on $[-1, 1]$ and any symmetric interval
$[-r, r]$ ($r > 0$), the dilation measure $t \mapsto \min(1, r e^t)$ is log-concave on $\mathbb{R}$. -/
@[category test, AMS 28 52 60]
theorem b_conjecture_uniform_1d {r : ℝ} (hr : 0 < r)
    {s t θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (min 1 (r * Real.exp s)) ^ (1 - θ) * (min 1 (r * Real.exp t)) ^ θ ≤
      min 1 (r * Real.exp ((1 - θ) * s + θ * t)) := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have h1 : (min 1 (r * Real.exp s)) ^ (1 - θ) * (min 1 (r * Real.exp t)) ^ θ ≤ 1 := by
    have hs : min 1 (r * Real.exp s) ≤ 1 := min_le_left _ _
    have ht : min 1 (r * Real.exp t) ≤ 1 := min_le_left _ _
    have hs0 : 0 ≤ min 1 (r * Real.exp s) := le_min zero_le_one (by positivity)
    have ht0 : 0 ≤ min 1 (r * Real.exp t) := le_min zero_le_one (by positivity)
    calc (min 1 (r * Real.exp s)) ^ (1 - θ) * (min 1 (r * Real.exp t)) ^ θ
        ≤ (1 : ℝ) ^ (1 - θ) * (1 : ℝ) ^ θ := by gcongr
      _ = 1 := by simp
  have h2 : (min 1 (r * Real.exp s)) ^ (1 - θ) * (min 1 (r * Real.exp t)) ^ θ ≤
      r * Real.exp ((1 - θ) * s + θ * t) := by
    have hs : min 1 (r * Real.exp s) ≤ r * Real.exp s := min_le_right _ _
    have ht : min 1 (r * Real.exp t) ≤ r * Real.exp t := min_le_right _ _
    have hs0 : 0 ≤ min 1 (r * Real.exp s) := le_min zero_le_one (by positivity)
    have ht0 : 0 ≤ min 1 (r * Real.exp t) := le_min zero_le_one (by positivity)
    calc (min 1 (r * Real.exp s)) ^ (1 - θ) * (min 1 (r * Real.exp t)) ^ θ
        ≤ (r * Real.exp s) ^ (1 - θ) * (r * Real.exp t) ^ θ := by gcongr
      _ = (r ^ (1 - θ) * (Real.exp s) ^ (1 - θ)) * (r ^ θ * (Real.exp t) ^ θ) := by
          rw [Real.mul_rpow (le_of_lt hr) (le_of_lt (Real.exp_pos s)),
              Real.mul_rpow (le_of_lt hr) (le_of_lt (Real.exp_pos t))]
      _ = (r ^ (1 - θ) * r ^ θ) * ((Real.exp s) ^ (1 - θ) * (Real.exp t) ^ θ) := by ring
      _ = r * Real.exp ((1 - θ) * s + θ * t) := by
          rw [← Real.rpow_add hr, show (1 - θ) + θ = 1 by ring, Real.rpow_one,
              ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
          congr 2; ring
  exact le_min h1 h2

end BConjecture
