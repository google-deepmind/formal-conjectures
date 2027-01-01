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
# Stein's Fourier restriction conjecture

The **Fourier restriction conjecture** for the paraboloid, proposed by Elias M. Stein in the late
1960s [St79], is one of the central open problems in Euclidean harmonic analysis.

In its dual (extension) formulation, let $n \ge 2$ and let $B^{n-1} \subset \mathbb{R}^{n-1}$ be
the open unit ball. The Fourier extension operator associated to the truncated paraboloid
$\mathbb{P}^{n-1} = \{(\xi, |\xi|^2) : \xi \in B^{n-1}\} \subset \mathbb{R}^n$ is defined for
integrable $f : B^{n-1} \to \mathbb{C}$ by
$$(E f)(x, t) = \int_{B^{n-1}} f(\xi)\, e^{2\pi i (x \cdot \xi + t |\xi|^2)}\, d\xi,
  \qquad (x, t) \in \mathbb{R}^{n-1} \times \mathbb{R}.$$

The conjecture asserts that for all $1 \le p \le \infty$ and $q < \infty$ satisfying the
necessary scaling and Knapp-example conditions
$$q > \frac{2n}{n-1} \qquad \text{and} \qquad
  \frac{n+1}{q} \le (n-1)\left(1 - \frac{1}{p}\right),$$
there exists a constant $C = C(n, p, q) < \infty$ such that
$$\|E f\|_{L^q(\mathbb{R}^{n-1} \times \mathbb{R})} \le C \|f\|_{L^p(B^{n-1})}.$$

## Known results
- In dimension $n = 2$, the conjecture was proved by Fefferman [Fe70] and Zygmund [Zy74].
- For $p = 2$ and $q \ge \frac{2(n+1)}{n-1}$ in all dimensions $n \ge 2$, the estimate is the
  Tomas–Stein theorem [To75].
- For all $n \ge 3$, the full conjecture remains open, despite major partial progress via
  bilinear, multilinear, and polynomial partitioning methods [Ta04].

## References
* [Fe70] C. Fefferman, *Inequalities for strongly singular convolution operators*,
  Acta Math. 124 (1970), 9–36.
* [Zy74] A. Zygmund, *On Fourier coefficients and transforms of functions of two variables*,
  Studia Math. 50 (1974), 189–201.
* [To75] P. A. Tomas, *A restriction theorem for the Fourier transform*,
  Bull. Amer. Math. Soc. 81 (1975), 477–478.
* [St79] E. M. Stein, *Some problems in harmonic analysis*,
  Harmonic analysis in Euclidean spaces (Proc. Sympos. Pure Math., Williams Coll., 1978),
  Part 1, Proc. Sympos. Pure Math. 35, Amer. Math. Soc. (1979), 3–20.
* [Ta04] T. Tao, *Some recent progress on the restriction conjecture*,
  Fourier analysis and convexity, Appl. Numer. Harmon. Anal., Birkhäuser (2004), 217–243,
  [arXiv:math/0311181](https://arxiv.org/abs/math/0311181).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace FourierRestrictionConjecture

/-- The Fourier extension operator associated to the truncated paraboloid
$\mathbb{P}^d = \{(\xi, \|\xi\|^2) : \|\xi\| < 1\} \subset \mathbb{R}^d \times \mathbb{R}$:
$$(E f)(x, t) = \int_{\|\xi\| < 1} f(\xi)\,
  \exp\!\bigl(2\pi i (\langle x, \xi \rangle + t\|\xi\|^2)\bigr)\, d\xi.$$ -/
noncomputable def paraboloidExtension {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℂ :=
  ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
    f ξ * Complex.exp ((2 * Real.pi * (⟪x, ξ⟫ + t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)

/-- The paraboloid Fourier extension of the zero function is identically zero. -/
@[category test, AMS 42]
theorem paraboloidExtension_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    paraboloidExtension (0 : EuclideanSpace ℝ (Fin d) → ℂ) x t = 0 := by
  simp [paraboloidExtension]

/-- Evaluating the paraboloid Fourier extension at the origin $(0, 0)$ yields the integral of $f$
over the unit ball. -/
@[category test, AMS 42]
theorem paraboloidExtension_zero_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    paraboloidExtension f 0 0 =
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, f ξ := by
  simp [paraboloidExtension]

/-- The paraboloid Fourier extension operator is homogeneous with respect to complex scalar
multiplication. -/
@[category API, AMS 42]
theorem paraboloidExtension_smul {d : ℕ} (c : ℂ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    paraboloidExtension (fun ξ => c * f ξ) x t = c * paraboloidExtension f x t := by
  simp only [paraboloidExtension, mul_assoc, integral_const_mul]

/-- The paraboloid Fourier extension operator is additive on integrable functions. -/
@[category API, AMS 42]
theorem paraboloidExtension_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IntegrableOn f (Metric.ball 0 1)) (hg : IntegrableOn g (Metric.ball 0 1))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    paraboloidExtension (fun ξ => f ξ + g ξ) x t =
      paraboloidExtension f x t + paraboloidExtension g x t := by
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
      Complex.exp ((2 * Real.pi * (⟪x, ξ⟫ + t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)) := by
    fun_prop
  have hbd : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖Complex.exp ((2 * Real.pi * (⟪x, ξ⟫ + t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)‖ ≤ 1 := fun ξ => by
    rw [Complex.norm_exp_ofReal_mul_I]
  have hf' : IntegrableOn (fun ξ =>
      f ξ * Complex.exp ((2 * Real.pi * (⟪x, ξ⟫ + t * ‖ξ‖ ^ 2) : ℝ) * Complex.I))
      (Metric.ball 0 1) := by
    refine hf.norm.mono' (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    filter_upwards with ξ
    calc ‖f ξ * Complex.exp ((2 * Real.pi * (⟪x, ξ⟫ + t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)‖
        = ‖f ξ‖ * ‖Complex.exp ((2 * Real.pi * (⟪x, ξ⟫ + t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)‖ :=
          norm_mul _ _
      _ ≤ ‖f ξ‖ * 1 := by gcongr; exact hbd ξ
      _ = ‖f ξ‖ := mul_one _
  have hg' : IntegrableOn (fun ξ =>
      g ξ * Complex.exp ((2 * Real.pi * (⟪x, ξ⟫ + t * ‖ξ‖ ^ 2) : ℝ) * Complex.I))
      (Metric.ball 0 1) := by
    refine hg.norm.mono' (hg.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    filter_upwards with ξ
    calc ‖g ξ * Complex.exp ((2 * Real.pi * (⟪x, ξ⟫ + t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)‖
        = ‖g ξ‖ * ‖Complex.exp ((2 * Real.pi * (⟪x, ξ⟫ + t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)‖ :=
          norm_mul _ _
      _ ≤ ‖g ξ‖ * 1 := by gcongr; exact hbd ξ
      _ = ‖g ξ‖ := mul_one _
  simp only [paraboloidExtension, add_mul]
  exact integral_add hf' hg'

/-- The trivial $L^1 \to L^\infty$ endpoint bound for the paraboloid Fourier extension operator:
$\|(E f)(x, t)\| \le \int_{B^d} \|f(\xi)\|\, d\xi$ for all $(x, t)$. -/
@[category API, AMS 42]
theorem norm_paraboloidExtension_le {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖paraboloidExtension f x t‖ ≤
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖f ξ‖ := by
  calc ‖paraboloidExtension f x t‖
      ≤ ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖f ξ * Complex.exp ((2 * Real.pi * (⟪x, ξ⟫ + t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖f ξ‖ := by
        congr 1 with ξ
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **Stein's Fourier restriction conjecture** (extension form for the paraboloid) [St79][Ta04]:
for every dimension $n \ge 3$, every $p \in [1, \infty]$, and every finite $q$ satisfying
$$q > \frac{2n}{n - 1} \qquad \text{and} \qquad
  \frac{n + 1}{q} \le (n - 1)\left(1 - \frac{1}{p}\right),$$
there exists a constant $C < \infty$ such that
$$\|E f\|_{L^q(\mathbb{R}^{n-1} \times \mathbb{R})} \le C \|f\|_{L^p(B^{n-1})}$$
for every integrable $f : B^{n-1} \to \mathbb{C}$. -/
@[category research open, AMS 42]
theorem fourier_restriction_conjecture (n : ℕ) (hn : 3 ≤ n) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (q : ℝ) (hq : (2 * n : ℝ) / (n - 1 : ℝ) < q)
    (hpq : (n + 1 : ℝ) / q ≤ (n - 1 : ℝ) * (1 - p⁻¹.toReal)) :
    ∃ C : NNReal, ∀ f : EuclideanSpace ℝ (Fin (n - 1)) → ℂ,
      IntegrableOn f (Metric.ball 0 1) →
      eLpNorm (fun z : EuclideanSpace ℝ (Fin (n - 1)) × ℝ => paraboloidExtension f z.1 z.2)
          (ENNReal.ofReal q) volume ≤
        (C : ℝ≥0∞) * eLpNorm f p (volume.restrict (Metric.ball 0 1)) := by
  sorry

/-- The three-dimensional $L^\infty \to L^q$ case of Stein's Fourier restriction conjecture:
for every $q > 3$, there exists $C < \infty$ such that
$\|E f\|_{L^q(\mathbb{R}^2 \times \mathbb{R})} \le C \|f\|_{L^\infty(B^2)}$
for all integrable $f : B^2 \to \mathbb{C}$. -/
@[category research open, AMS 42]
theorem fourier_restriction_conjecture.variants.dim_three_linfty (q : ℝ) (hq : 3 < q) :
    ∃ C : NNReal, ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ,
      IntegrableOn f (Metric.ball 0 1) →
      eLpNorm (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => paraboloidExtension f z.1 z.2)
          (ENNReal.ofReal q) volume ≤
        (C : ℝ≥0∞) * eLpNorm f ⊤ (volume.restrict (Metric.ball 0 1)) := by
  sorry

end FourierRestrictionConjecture
