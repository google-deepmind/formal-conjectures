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
# Interior $C^{1,\alpha}$ regularity for the infinity Laplacian with bounded forcing

The unnormalized infinity Laplacian of a $C^2$ function $\phi : \mathbb{R}^d \to \mathbb{R}$ is
$$
\Delta_\infty \phi(x) = \langle D^2 \phi(x) D\phi(x), D\phi(x) \rangle
  = \sum_{i,j=1}^d \partial_i \partial_j \phi(x)\,\partial_i \phi(x)\,\partial_j \phi(x).
$$
For $M \ge 0$, a continuous function $u$ on an open set $\Omega \subset \mathbb{R}^d$ satisfies
$|\Delta_\infty u| \le M$ in the viscosity sense if every $C^2$ upper test function $\phi$ at
$x \in \Omega$ satisfies $\Delta_\infty \phi(x) \ge -M$ and every $C^2$ lower test function $\phi$
at $x \in \Omega$ satisfies $\Delta_\infty \phi(x) \le M$ (including tests with $D\phi(x) = 0$).
In particular, this includes viscosity solutions of the inhomogeneous equation
$\Delta_\infty u = f$ with bounded continuous forcing $f$ [LW08], with $M = \|f\|_\infty$.

The main conjecture (posed in
[Issue #7198](https://github.com/google-deepmind/formal-conjectures/issues/7198)) asserts that for
every $d \ge 2$, there exist constants $\alpha_d \in (0, 1/3]$ and $C_d > 0$ depending only on $d$
such that every bounded continuous viscosity solution of $|\Delta_\infty u| \le M$ on
$B_R(x_0) \subset \mathbb{R}^d$ belongs to $C^{1,\alpha_d}(B_{R/2}(x_0))$ with the quantitative
interior gradient estimate
$$
\|Du\|_{L^\infty(B_{R/2}(x_0))} + R^{\alpha_d}[Du]_{C^{0,\alpha_d}(B_{R/2}(x_0))}
  \le C_d \left(\frac{\mathrm{osc}_{B_R(x_0)} u}{R} + (RM)^{1/3}\right).
$$
Even in the homogeneous case $M = 0$, interior $C^{1,\alpha}$ (and even $C^1$) regularity for
infinity-harmonic functions in dimensions $d \ge 3$ is a famous open problem. In dimension $d = 2$
and $M = 0$, Evans and Savin [ES08] proved interior $C^{1,\alpha}$ regularity. In all dimensions
$d \ge 2$ and $M = 0$, Evans and Smart [ES11] proved everywhere differentiability. Aronsson's
explicit infinity-harmonic solution $u(x) = |x_1|^{4/3} - |x_2|^{4/3}$ [Ar84] (and the
bounded-forcing example $u(x) = |x_1|^{4/3}$ with $\Delta_\infty u = 64/81$) shows that the Hölder
exponent cannot exceed $1/3$. An unrefereed proof note is linked from Issue #7198 at
[KitaKen1](https://github.com/KitaKen1/infinity-laplacian-bounded-forcing).

*References:*
* [Issue #7198](https://github.com/google-deepmind/formal-conjectures/issues/7198)
* [Ar84] Aronsson, G. (1984). "On certain singular solutions of the partial differential equation
  $u_x^2 u_{xx} + 2u_x u_y u_{xy} + u_y^2 u_{yy} = 0$." *Manuscripta Math.* 47, pp. 133--151.
  [doi:10.1007/BF01174590](https://doi.org/10.1007/BF01174590)
* [ES08] Evans, L. C. and Savin, O. (2008). "$C^{1,\alpha}$ regularity for infinity harmonic
  functions in two dimensions." *Calc. Var. Partial Differential Equations* 32, pp. 325--347.
  [doi:10.1007/s00526-007-0143-4](https://doi.org/10.1007/s00526-007-0143-4)
* [LW08] Lu, G. and Wang, P. (2008). "Inhomogeneous infinity Laplace equation." *Adv. Math.* 217,
  pp. 1838--1868. [doi:10.1016/j.aim.2007.11.020](https://doi.org/10.1016/j.aim.2007.11.020)
* [ES11] Evans, L. C. and Smart, C. K. (2011). "Everywhere differentiability of infinity harmonic
  functions." *Calc. Var. Partial Differential Equations* 42, pp. 289--299.
  [doi:10.1007/s00526-010-0388-1](https://doi.org/10.1007/s00526-010-0388-1)
-/

@[expose] public section

namespace InfinityLaplacianRegularity

/-- The unnormalized infinity Laplacian $\Delta_\infty \phi(x) = D^2\phi(x)(\nabla\phi(x),
\nabla\phi(x))$ on $\mathbb{R}^d$. -/
noncomputable def infinityLaplacian {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) x (gradient φ x) (gradient φ x)

/-- `u` is a viscosity subsolution of $\Delta_\infty u \ge c$ on `Ω`: at every $x \in \Omega$,
every test function $\phi$ that is $C^2$ at $x$ such that $u - \phi$ has a local maximum on
$\Omega$ at $x$ satisfies $\Delta_\infty \phi(x) \ge c$. -/
def IsInfLaplacianSubsolution {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiffAt ℝ 2 φ x → IsLocalMaxOn (u - φ) Ω x → c ≤ infinityLaplacian φ x

/-- `u` is a viscosity supersolution of $\Delta_\infty u \le c$ on `Ω`: at every $x \in \Omega$,
every test function $\phi$ that is $C^2$ at $x$ such that $u - \phi$ has a local minimum on
$\Omega$ at $x$ satisfies $\Delta_\infty \phi(x) \le c$. -/
def IsInfLaplacianSupersolution {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiffAt ℝ 2 φ x → IsLocalMinOn (u - φ) Ω x → infinityLaplacian φ x ≤ c

/-- `u` satisfies $|\Delta_\infty u| \le M$ in the viscosity sense on `Ω`, i.e. every $C^2$ upper
test satisfies $\Delta_\infty \phi \ge -M$ and every $C^2$ lower test satisfies
$\Delta_\infty \phi \le M$. -/
def IsInfLaplacianBoundedForcing {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (M : ℝ) : Prop :=
  IsInfLaplacianSubsolution u Ω (-M) ∧ IsInfLaplacianSupersolution u Ω M

/-- `u` is infinity-harmonic on `Ω`, i.e. $\Delta_\infty u = 0$ in the viscosity sense on `Ω`. -/
def IsInfHarmonic {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsInfLaplacianBoundedForcing u Ω 0

/-- The oscillation $\mathrm{osc}_E u = \sup_E u - \inf_E u$ of a real-valued function on `E`. -/
noncomputable def oscillation {X : Type*} (u : X → ℝ) (E : Set X) : ℝ :=
  sSup (u '' E) - sInf (u '' E)

/-- The supremum norm $\|g\|_{L^\infty(E)} = \sup_{x \in E} \|g(x)\|$ on `E`. -/
noncomputable def supNormOn {X F : Type*} [Norm F] (g : X → F) (E : Set X) : ℝ :=
  sSup ((fun x => ‖g x‖) '' E)

/-- The $\alpha$-Hölder difference quotients of `g` on `E`. -/
def holderQuotients {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    (g : X → F) (α : ℝ) (E : Set X) : Set ℝ :=
  { r : ℝ | ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ r = ‖g x - g y‖ / dist x y ^ α }

/-- The $\alpha$-Hölder seminorm
$[g]_{C^{0,\alpha}(E)} = \sup_{x \ne y \in E} \frac{\|g(x) - g(y)\|}{\|x - y\|^\alpha}$. -/
noncomputable def holderSeminormOn {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    (g : X → F) (α : ℝ) (E : Set X) : ℝ :=
  sSup (holderQuotients g α E)

/-- `u` belongs to $C^{1,\alpha}(E)$: it is $C^1$ on `E` and its Fréchet derivative is
$\alpha$-Hölder continuous on `E`. -/
def IsC1AlphaOn {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ContDiffOn ℝ 1 u E ∧
    ∃ L : ℝ, ∀ x ∈ E, ∀ y ∈ E, ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ L * dist x y ^ α

/-- Aronsson's singular infinity-harmonic function $u(x) = |x_0|^{4/3} - |x_1|^{4/3}$ on
$\mathbb{R}^d$ ($d \ge 2$). -/
noncomputable def aronssonFun {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |x ⟨0, by omega⟩| ^ ((4 : ℝ) / 3) - |x ⟨1, by omega⟩| ^ ((4 : ℝ) / 3)

/-! ### Main conjecture and known variants -/

/--
**Interior $C^{1,\alpha}$ regularity for the infinity Laplacian with bounded forcing**
([Issue #7198](https://github.com/google-deepmind/formal-conjectures/issues/7198)).

For every integer $d \ge 2$, there exist constants $\alpha_d \in (0, 1/3]$ and $C_d > 0$, depending
only on $d$, such that for every $R > 0$, $M \ge 0$, and $x_0 \in \mathbb{R}^d$, every bounded
continuous function $u$ on $B_R(x_0)$ satisfying $|\Delta_\infty u| \le M$ in the viscosity sense
belongs to $C^{1,\alpha_d}(B_{R/2}(x_0))$ and satisfies
$$
\|Du\|_{L^\infty(B_{R/2}(x_0))} + R^{\alpha_d}[Du]_{C^{0,\alpha_d}(B_{R/2}(x_0))}
  \le C_d \left(\frac{\mathrm{osc}_{B_R(x_0)} u}{R} + (RM)^{1/3}\right).
$$
-/
@[category research open, AMS 35]
theorem infinity_laplacian_interior_c1_alpha (d : ℕ) (hd : 2 ≤ d) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 / 3 ∧ 0 < C ∧
      ∀ (R M : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        0 < R → 0 ≤ M →
        ContinuousOn u (Metric.ball x₀ R) →
        Bornology.IsBounded (u '' Metric.ball x₀ R) →
        IsInfLaplacianBoundedForcing u (Metric.ball x₀ R) M →
        IsC1AlphaOn u α (Metric.ball x₀ (R / 2)) ∧
          supNormOn (fderiv ℝ u) (Metric.ball x₀ (R / 2)) +
            R ^ α * holderSeminormOn (fderiv ℝ u) α (Metric.ball x₀ (R / 2)) ≤
              C * (oscillation u (Metric.ball x₀ R) / R + (R * M) ^ ((1 : ℝ) / 3)) := by
  sorry

/--
**Homogeneous interior $C^{1,\alpha}$ regularity in dimensions $d \ge 3$.**
Even without forcing ($M = 0$), whether infinity-harmonic functions in dimensions $d \ge 3$ enjoy
interior $C^{1,\alpha}$ regularity remains open.
-/
@[category research open, AMS 35]
theorem infinity_laplacian_interior_c1_alpha.variants.homogeneous (d : ℕ) (hd : 3 ≤ d) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 / 3 ∧ 0 < C ∧
      ∀ (R : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        0 < R →
        ContinuousOn u (Metric.ball x₀ R) →
        Bornology.IsBounded (u '' Metric.ball x₀ R) →
        IsInfHarmonic u (Metric.ball x₀ R) →
        IsC1AlphaOn u α (Metric.ball x₀ (R / 2)) ∧
          supNormOn (fderiv ℝ u) (Metric.ball x₀ (R / 2)) +
            R ^ α * holderSeminormOn (fderiv ℝ u) α (Metric.ball x₀ (R / 2)) ≤
              C * (oscillation u (Metric.ball x₀ R) / R) := by
  sorry

/--
**Evans–Savin theorem** [ES08]: In dimension $d = 2$ with zero forcing ($M = 0$), bounded
continuous infinity-harmonic functions on $B_R(x_0)$ are locally $C^{1,\alpha}$ with the universal
interior gradient estimate.
-/
@[category research solved, AMS 35]
theorem infinity_laplacian_interior_c1_alpha.variants.evans_savin :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 / 3 ∧ 0 < C ∧
      ∀ (R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
        (u : EuclideanSpace ℝ (Fin 2) → ℝ),
        0 < R →
        ContinuousOn u (Metric.ball x₀ R) →
        Bornology.IsBounded (u '' Metric.ball x₀ R) →
        IsInfHarmonic u (Metric.ball x₀ R) →
        IsC1AlphaOn u α (Metric.ball x₀ (R / 2)) ∧
          supNormOn (fderiv ℝ u) (Metric.ball x₀ (R / 2)) +
            R ^ α * holderSeminormOn (fderiv ℝ u) α (Metric.ball x₀ (R / 2)) ≤
              C * (oscillation u (Metric.ball x₀ R) / R) := by
  sorry

/--
**Evans–Smart theorem** [ES11]: Every continuous viscosity solution of $\Delta_\infty u = 0$ on an
open subset $\Omega \subset \mathbb{R}^d$ is differentiable at every point of $\Omega$.
-/
@[category research solved, AMS 35]
theorem infinity_laplacian_interior_c1_alpha.variants.evans_smart (d : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (hcont : ContinuousOn u Ω)
    (hharm : IsInfHarmonic u Ω) :
    ∀ x ∈ Ω, DifferentiableAt ℝ u x := by
  sorry

/--
**Aronsson's $4/3$ barrier** [Ar84]: For $d \ge 2$, the function
$u(x) = |x_0|^{4/3} - |x_1|^{4/3}$ is bounded, continuous, and infinity-harmonic on $B_1(0)$, yet
fails to belong to $C^{1,\alpha}(B_{1/2}(0))$ for every $\alpha > 1/3$. Thus the regularity
exponent in the conjecture cannot exceed $1/3$.
-/
@[category research solved, AMS 35]
theorem infinity_laplacian_interior_c1_alpha.variants.aronsson_barrier (d : ℕ) (hd : 2 ≤ d) :
    ContinuousOn (aronssonFun hd) (Metric.ball 0 1) ∧
      Bornology.IsBounded (aronssonFun hd '' Metric.ball 0 1) ∧
      IsInfHarmonic (aronssonFun hd) (Metric.ball 0 1) ∧
      ∀ α : ℝ, 1 / 3 < α → ¬ IsC1AlphaOn (aronssonFun hd) α (Metric.ball 0 (1 / 2)) := by
  sorry

/-! ### API lemmas -/

/-- The infinity Laplacian of a constant function vanishes everywhere. -/
@[category API, AMS 35]
theorem infinityLaplacian_const {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    infinityLaplacian (fun _ => c) x = 0 := by
  simp [infinityLaplacian, gradient]

/-- Adding a constant does not change the infinity Laplacian. -/
@[category API, AMS 35]
theorem infinityLaplacian_add_const {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    infinityLaplacian (fun y => φ y + c) x = infinityLaplacian φ x := by
  have hfd : fderiv ℝ (fun y => φ y + c) = fderiv ℝ φ := by
    ext y v
    simp [fderiv_add_const]
  simp [infinityLaplacian, gradient, hfd]

/-- Every affine function $x \mapsto L(x) + c$ has zero infinity Laplacian. -/
@[category API, AMS 35]
theorem infinityLaplacian_affine {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    infinityLaplacian (fun y => L y + c) x = 0 := by
  have hfd : fderiv ℝ (fun y => L y + c) = fun _ => L := by
    funext y
    rw [fderiv_add_const]
    exact L.hasFDerivAt.fderiv
  simp [infinityLaplacian, hfd]

/-- The infinity Laplacian is homogeneous of degree $3$ under scalar multiplication. -/
@[category API, AMS 35]
theorem infinityLaplacian_smul {d : ℕ} (a : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hφ : ContDiffAt ℝ 2 φ x) :
    infinityLaplacian (fun y => a * φ y) x = a ^ 3 * infinityLaplacian φ x := by
  have hdiff_ev : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by decide)).mono fun y hy => hy.differentiableAt (by decide)
  have hfd_eq : fderiv ℝ (fun y => a * φ y) =ᶠ[nhds x] fun y => a • fderiv ℝ φ y := by
    filter_upwards [hdiff_ev] with y hy
    exact fderiv_const_mul hy a
  have hfd_x : fderiv ℝ (fun y => a * φ y) x = a • fderiv ℝ φ x := hfd_eq.self_of_nhds
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  have h2 : fderiv ℝ (fderiv ℝ (fun y => a * φ y)) x = a • fderiv ℝ (fderiv ℝ φ) x := by
    rw [hfd_eq.fderiv_eq]
    have hsmul : HasFDerivAt (fun y => a • fderiv ℝ φ y) (a • fderiv ℝ (fderiv ℝ φ) x) x :=
      hfd_diff.hasFDerivAt.const_smul a
    exact hsmul.fderiv
  simp only [infinityLaplacian, gradient, hfd_x, h2, map_smul, smul_apply, smul_eq_mul]
  ring

/-- Negating a $C^2$ function negates its infinity Laplacian. -/
@[category API, AMS 35]
theorem infinityLaplacian_neg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hφ : ContDiffAt ℝ 2 φ x) :
    infinityLaplacian (-φ) x = -infinityLaplacian φ x := by
  have h : (-φ) = fun y => (-1 : ℝ) * φ y := by ext y; simp
  rw [h, infinityLaplacian_smul (-1) φ x hφ]
  ring

/-- Translation invariance of the infinity Laplacian. -/
@[category API, AMS 35]
theorem infinityLaplacian_comp_add_right {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x₀ : EuclideanSpace ℝ (Fin d)) :
    infinityLaplacian (fun y => φ (y + x₀)) x = infinityLaplacian φ (x + x₀) := by
  have hfd_eq : fderiv ℝ (fun y => φ (y + x₀)) = fun y => fderiv ℝ φ (y + x₀) := by
    funext y
    exact fderiv_comp_add_right x₀
  have h2 : fderiv ℝ (fderiv ℝ (fun y => φ (y + x₀))) x = fderiv ℝ (fderiv ℝ φ) (x + x₀) := by
    rw [hfd_eq]
    exact fderiv_comp_add_right x₀
  rw [infinityLaplacian, infinityLaplacian, h2, gradient, gradient, hfd_eq]

/-- Spatial scaling law of the infinity Laplacian: $\Delta_\infty (\phi(r \cdot))(x) = r^4
\Delta_\infty \phi(r x)$. -/
@[category API, AMS 35]
theorem infinityLaplacian_comp_smul {d : ℕ} (r : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hφ : ContDiffAt ℝ 2 φ (r • x)) :
    infinityLaplacian (fun y => φ (r • y)) x = r ^ 4 * infinityLaplacian φ (r • x) := by
  have hcont_smul : Continuous (fun y : EuclideanSpace ℝ (Fin d) => r • y) :=
    continuous_id.const_smul r
  have hdiff_ev : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ (r • y) := by
    have h1 : ∀ᶠ z in nhds (r • x), DifferentiableAt ℝ φ z :=
      (hφ.eventually (by decide)).mono fun z hz => hz.differentiableAt (by decide)
    exact hcont_smul.continuousAt.eventually h1
  have hfd_eq : fderiv ℝ (fun y => φ (r • y)) =ᶠ[nhds x] fun y => r • fderiv ℝ φ (r • y) := by
    filter_upwards [hdiff_ev] with y hy
    have hcomp : HasFDerivAt (fun z => φ (r • z))
        ((fderiv ℝ φ (r • y)).comp (r • ContinuousLinearMap.id ℝ _)) y :=
      hy.hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul r)
    rw [hcomp.fderiv]
    ext v
    simp
  have hfd_x : fderiv ℝ (fun y => φ (r • y)) x = r • fderiv ℝ φ (r • x) := hfd_eq.self_of_nhds
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) (r • x) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  have h2 : fderiv ℝ (fderiv ℝ (fun y => φ (r • y))) x =
      (r ^ 2) • fderiv ℝ (fderiv ℝ φ) (r • x) := by
    rw [hfd_eq.fderiv_eq]
    have hcomp : HasFDerivAt (fun y => fderiv ℝ φ (r • y))
        ((fderiv ℝ (fderiv ℝ φ) (r • x)).comp (r • ContinuousLinearMap.id ℝ _)) x :=
      hfd_diff.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)
    have hsmul : HasFDerivAt (fun y => r • fderiv ℝ φ (r • y))
        (r • ((fderiv ℝ (fderiv ℝ φ) (r • x)).comp (r • ContinuousLinearMap.id ℝ _))) x :=
      hcomp.const_smul r
    rw [hsmul.fderiv]
    ext v w
    simp [pow_two, mul_assoc]
  simp only [infinityLaplacian, gradient, hfd_x, h2, map_smul, smul_apply, smul_eq_mul]
  ring

/-- Symmetry of $|\Delta_\infty u| \le M$ under negation. -/
@[category API, AMS 35]
theorem isInfLaplacianBoundedForcing_neg {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {M : ℝ} :
    IsInfLaplacianBoundedForcing (-u) Ω M ↔ IsInfLaplacianBoundedForcing u Ω M := by
  have aux : ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
      IsInfLaplacianBoundedForcing v Ω M → IsInfLaplacianBoundedForcing (-v) Ω M := by
    intro v ⟨hsub, hsup⟩
    refine ⟨?_, ?_⟩
    · intro x hx φ hφ hmax
      have hmin : IsLocalMinOn (v - (-φ)) Ω x := by
        have : (v - (-φ)) = -((-v) - φ) := by ext y; simp; ring
        rw [this]
        exact hmax.neg
      have hle := hsup x hx (-φ) hφ.neg hmin
      rw [infinityLaplacian_neg φ x hφ] at hle
      linarith
    · intro x hx φ hφ hmin
      have hmax : IsLocalMaxOn (v - (-φ)) Ω x := by
        have : (v - (-φ)) = -((-v) - φ) := by ext y; simp; ring
        rw [this]
        exact hmin.neg
      have hge := hsub x hx (-φ) hφ.neg hmax
      rw [infinityLaplacian_neg φ x hφ] at hge
      linarith
  exact ⟨fun h => by simpa using aux (-u) h, aux u⟩

/-- Adding a constant preserves $|\Delta_\infty u| \le M$ in the viscosity sense. -/
@[category API, AMS 35]
theorem isInfLaplacianBoundedForcing_add_const {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {M : ℝ} (c : ℝ)
    (hu : IsInfLaplacianBoundedForcing u Ω M) :
    IsInfLaplacianBoundedForcing (fun y => u y + c) Ω M := by
  refine ⟨?_, ?_⟩
  · intro x hx φ hφ hmax
    have hmax' : IsLocalMaxOn (u - (fun y => φ y - c)) Ω x := by
      convert hmax using 1
      ext y; simp [sub_eq_add_neg]; ring
    have h := hu.1 x hx (fun y => φ y - c) (hφ.sub contDiffAt_const) hmax'
    simpa [sub_eq_add_neg, infinityLaplacian_add_const] using h
  · intro x hx φ hφ hmin
    have hmin' : IsLocalMinOn (u - (fun y => φ y - c)) Ω x := by
      convert hmin using 1
      ext y; simp [sub_eq_add_neg]; ring
    have h := hu.2 x hx (fun y => φ y - c) (hφ.sub contDiffAt_const) hmin'
    simpa [sub_eq_add_neg, infinityLaplacian_add_const] using h

/-- Monotonicity of $|\Delta_\infty u| \le M$ in the forcing bound `M`. -/
@[category API, AMS 35]
theorem isInfLaplacianBoundedForcing_mono {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂)
    (hu : IsInfLaplacianBoundedForcing u Ω M₁) :
    IsInfLaplacianBoundedForcing u Ω M₂ :=
  ⟨fun x hx φ hφ hmax => le_trans (neg_le_neg hM) (hu.1 x hx φ hφ hmax),
    fun x hx φ hφ hmin => le_trans (hu.2 x hx φ hφ hmin) hM⟩

/-- Second derivative test along a line: if a $C^2$ function $g : \mathbb{R}^d \to \mathbb{R}$ has
a local minimum at $x$, then $D^2 g(x)(v, v) \ge 0$ for every direction $v$. -/
@[category API, AMS 35]
theorem second_fderiv_nonneg_of_isLocalMin {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 g x) (hmin : IsLocalMin g x)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ fderiv ℝ (fderiv ℝ g) x v v := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t => x + t • v
  let h : ℝ → ℝ := fun t => g (γ t)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_zero : γ 0 = x := by simp [γ]
  have hh_min : IsLocalMin h 0 := by
    have h1 : ∀ᶠ z in nhds (γ 0), g (γ 0) ≤ g z := hγ_zero.symm ▸ hmin
    exact hγ_cont.continuousAt.eventually h1
  have hγ_diff : ∀ t : ℝ, HasDerivAt γ v t := fun t => by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x
  have hg_ev : ∀ᶠ z in nhds x, DifferentiableAt ℝ g z :=
    (hg.eventually (by decide)).mono fun z hz => hz.differentiableAt (by decide)
  have hh_deriv_ev : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt h (fderiv ℝ g (γ t) v) t := by
    have h1 : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ g (γ t) :=
      hγ_cont.continuousAt (x := (0 : ℝ)) |>.eventually (hγ_zero ▸ hg_ev)
    filter_upwards [h1] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hγ_diff t)
  have hh'_eq : deriv h =ᶠ[nhds (0 : ℝ)] fun t => fderiv ℝ g (γ t) v :=
    hh_deriv_ev.mono fun t ht => ht.deriv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  have hh'' : HasDerivAt (deriv h) (fderiv ℝ (fderiv ℝ g) x v v) 0 := by
    have hcomp : HasDerivAt (fun t => fderiv ℝ g (γ t) v) (fderiv ℝ (fderiv ℝ g) x v v) 0 := by
      have hfd' : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) (γ 0) :=
        hγ_zero.symm ▸ hfd_diff.hasFDerivAt
      have h1 : HasDerivAt (fun t => fderiv ℝ g (γ t)) (fderiv ℝ (fderiv ℝ g) x v) 0 :=
        hfd'.comp_hasDerivAt 0 (hγ_diff 0)
      exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h1
    exact hcomp.congr_of_eventuallyEq hh'_eq
  have hh'_zero : deriv h 0 = 0 := hh_min.deriv_eq_zero
  by_contra hneg
  push Not at hneg
  have hslope := hh''.tendsto_slope_zero_right
  have hev_neg : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), deriv h t < 0 := by
    have h1 := hslope.eventually (Iio_mem_nhds hneg)
    filter_upwards [h1, self_mem_nhdsWithin] with t ht htpos
    simp only [zero_add, hh'_zero, sub_zero, smul_eq_mul] at ht
    nlinarith [inv_pos.mpr htpos]
  have hdiff_ev' : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ h t :=
    hh_deriv_ev.mono fun t ht => ht.differentiableAt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  obtain ⟨δ₁, hδ₁, hneg_on⟩ := hev_neg
  rw [Metric.eventually_nhds_iff] at hdiff_ev'
  obtain ⟨δ₂, hδ₂, hdiff_on⟩ := hdiff_ev'
  have hmin_ev : ∀ᶠ t in nhds (0 : ℝ), h 0 ≤ h t := hh_min
  rw [Metric.eventually_nhds_iff] at hmin_ev
  obtain ⟨δ₃, hδ₃, hmin_on⟩ := hmin_ev
  set ε := min δ₁ (min δ₂ δ₃) / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt₁ : ε < δ₁ := by
    have : min δ₁ (min δ₂ δ₃) ≤ δ₁ := min_le_left _ _
    dsimp only [ε]; linarith
  have hε_lt₂ : ε < δ₂ := by
    have : min δ₁ (min δ₂ δ₃) ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [ε]; linarith
  have hε_lt₃ : ε < δ₃ := by
    have : min δ₁ (min δ₂ δ₃) ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [ε]; linarith
  have hmvt : ∃ c ∈ Set.Ioo 0 ε, deriv h c = (h ε - h 0) / (ε - 0) := by
    apply exists_deriv_eq_slope h hε_pos
    · intro t ht
      apply (hdiff_on (y := t) _).continuousAt.continuousWithinAt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hε_lt₂
    · intro t ht
      apply (hdiff_on (y := t) _).differentiableWithinAt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
      exact lt_trans ht.2 hε_lt₂
  obtain ⟨c, ⟨hc0, hcε⟩, hceqn⟩ := hmvt
  have hc_neg : deriv h c < 0 := hneg_on (y := c) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc0]; exact lt_trans hcε hε_lt₁) hc0
  have hε_ge : h 0 ≤ h ε := hmin_on (y := ε) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt₃)
  have hdiv_nonneg : 0 ≤ (h ε - h 0) / (ε - 0) := div_nonneg (sub_nonneg.mpr hε_ge) (by linarith)
  linarith

/-- Classical consistency: every $C^2$ function on an open set `Ω` with $|\Delta_\infty u(x)| \le M$
everywhere on `Ω` satisfies $|\Delta_\infty u| \le M$ in the viscosity sense on `Ω`. -/
@[category API, AMS 35]
theorem isInfLaplacianBoundedForcing_of_contDiffOn {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {M : ℝ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hbound : ∀ x ∈ Ω, |infinityLaplacian u x| ≤ M) :
    IsInfLaplacianBoundedForcing u Ω M := by
  refine ⟨?_, ?_⟩
  · intro x hx φ hφ hmax
    have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
    have hmax' : IsLocalMax (u - φ) x := hmax.isLocalMax (hΩ.mem_nhds hx)
    have hmin_g : IsLocalMin (fun y => φ y - u y) x := by
      filter_upwards [hmax'] with y hy
      simp only [Pi.sub_apply] at hy
      linarith
    have hfd_zero : fderiv ℝ (fun y => φ y - u y) x = 0 := hmin_g.fderiv_eq_zero
    have hfd_eq : fderiv ℝ φ x = fderiv ℝ u x := by
      have hsub := fderiv_sub (hφ.differentiableAt (by decide)) (hu_at.differentiableAt (by decide))
      exact sub_eq_zero.mp (hsub ▸ hfd_zero)
    have h2_nonneg := second_fderiv_nonneg_of_isLocalMin (hφ.sub hu_at) hmin_g (gradient φ x)
    have hfd_ev : fderiv ℝ (fun y => φ y - u y) =ᶠ[nhds x] fun y => fderiv ℝ φ y - fderiv ℝ u y :=
      by
        have h1 := (hφ.eventually (by decide)).mono fun y hy => hy.differentiableAt (by decide)
        have h2 := (hu_at.eventually (by decide)).mono fun y hy => hy.differentiableAt (by decide)
        filter_upwards [h1, h2] with y hy1 hy2
        exact fderiv_sub hy1 hy2
    have h2_sub : fderiv ℝ (fderiv ℝ (fun y => φ y - u y)) x =
        fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ u) x := by
      rw [hfd_ev.fderiv_eq]
      exact fderiv_sub ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide))
        ((hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide))
    rw [h2_sub] at h2_nonneg
    have hle : infinityLaplacian u x ≤ infinityLaplacian φ x := by
      have hgrad : gradient φ x = gradient u x := by simp [gradient, hfd_eq]
      simp only [infinityLaplacian, ← hgrad]
      simpa using h2_nonneg
    linarith [(abs_le.mp (hbound x hx)).1]
  · intro x hx φ hφ hmin
    have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
    have hmin_g : IsLocalMin (fun y => u y - φ y) x := hmin.isLocalMin (hΩ.mem_nhds hx)
    have hfd_zero : fderiv ℝ (fun y => u y - φ y) x = 0 := hmin_g.fderiv_eq_zero
    have hfd_eq : fderiv ℝ u x = fderiv ℝ φ x := by
      have hsub := fderiv_sub (hu_at.differentiableAt (by decide)) (hφ.differentiableAt (by decide))
      exact sub_eq_zero.mp (hsub ▸ hfd_zero)
    have h2_nonneg := second_fderiv_nonneg_of_isLocalMin (hu_at.sub hφ) hmin_g (gradient φ x)
    have hfd_ev : fderiv ℝ (fun y => u y - φ y) =ᶠ[nhds x] fun y => fderiv ℝ u y - fderiv ℝ φ y :=
      by
        have h1 := (hu_at.eventually (by decide)).mono fun y hy => hy.differentiableAt (by decide)
        have h2 := (hφ.eventually (by decide)).mono fun y hy => hy.differentiableAt (by decide)
        filter_upwards [h1, h2] with y hy1 hy2
        exact fderiv_sub hy1 hy2
    have h2_sub : fderiv ℝ (fderiv ℝ (fun y => u y - φ y)) x =
        fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ φ) x := by
      rw [hfd_ev.fderiv_eq]
      exact fderiv_sub ((hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide))
        ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide))
    rw [h2_sub] at h2_nonneg
    have hle : infinityLaplacian φ x ≤ infinityLaplacian u x := by
      have hgrad : gradient u x = gradient φ x := by simp [gradient, hfd_eq]
      simp only [infinityLaplacian, hgrad]
      simpa using h2_nonneg
    linarith [(abs_le.mp (hbound x hx)).2]

/-- Every affine function is infinity-harmonic on any open set. -/
@[category API, AMS 35]
theorem isInfHarmonic_affine {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) :
    IsInfHarmonic (fun y => L y + c) Ω := by
  apply isInfLaplacianBoundedForcing_of_contDiffOn hΩ
  · exact (L.contDiff.add contDiff_const).contDiffOn
  · intro x _
    simp [infinityLaplacian_affine]

/-- Translation invariance of $|\Delta_\infty u| \le M$ on balls. -/
@[category API, AMS 35]
theorem isInfLaplacianBoundedForcing_translate {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R M : ℝ}
    (hu : IsInfLaplacianBoundedForcing u (Metric.ball x₀ R) M) :
    IsInfLaplacianBoundedForcing (fun y => u (y + x₀)) (Metric.ball 0 R) M := by
  have hmem : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, y + x₀ ∈ Metric.ball x₀ R := by
    intro y hy
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) => z + (-x₀)) :=
    continuous_id.add continuous_const
  refine ⟨?_, ?_⟩
  · intro y hy φ hφ hmax
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z => φ (z + (-x₀))
    have hψ_at : ContDiffAt ℝ 2 ψ (y + x₀) := by
      have hφ' : ContDiffAt ℝ 2 φ ((y + x₀) + (-x₀)) := by simpa [add_assoc] using hφ
      exact hφ'.comp (y + x₀) (contDiffAt_id.add contDiffAt_const)
    have hmax_nhds : IsLocalMax ((fun w => u (w + x₀)) - φ) y :=
      hmax.isLocalMax (Metric.isOpen_ball.mem_nhds hy)
    have hmax' : IsLocalMaxOn (u - ψ) (Metric.ball x₀ R) (y + x₀) := by
      have h1 : ∀ᶠ w in nhds ((y + x₀) + (-x₀)),
          u (w + x₀) - φ w ≤ u (y + x₀) - φ y := by
        rw [add_neg_cancel_right]
        exact hmax_nhds
      have h2 := hcont.continuousAt (x := y + x₀) |>.eventually h1
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [h2] with z hz
      simpa [ψ, Pi.sub_apply, add_assoc] using hz
    have h := hu.1 (y + x₀) (hmem y hy) ψ hψ_at hmax'
    have hlap : infinityLaplacian ψ (y + x₀) = infinityLaplacian φ y := by
      simpa [ψ, add_assoc] using infinityLaplacian_comp_add_right φ (y + x₀) (-x₀)
    rwa [hlap] at h
  · intro y hy φ hφ hmin
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z => φ (z + (-x₀))
    have hψ_at : ContDiffAt ℝ 2 ψ (y + x₀) := by
      have hφ' : ContDiffAt ℝ 2 φ ((y + x₀) + (-x₀)) := by simpa [add_assoc] using hφ
      exact hφ'.comp (y + x₀) (contDiffAt_id.add contDiffAt_const)
    have hmin_nhds : IsLocalMin ((fun w => u (w + x₀)) - φ) y :=
      hmin.isLocalMin (Metric.isOpen_ball.mem_nhds hy)
    have hmin' : IsLocalMinOn (u - ψ) (Metric.ball x₀ R) (y + x₀) := by
      have h1 : ∀ᶠ w in nhds ((y + x₀) + (-x₀)),
          u (y + x₀) - φ y ≤ u (w + x₀) - φ w := by
        rw [add_neg_cancel_right]
        exact hmin_nhds
      have h2 := hcont.continuousAt (x := y + x₀) |>.eventually h1
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [h2] with z hz
      simpa [ψ, Pi.sub_apply, add_assoc] using hz
    have h := hu.2 (y + x₀) (hmem y hy) ψ hψ_at hmin'
    have hlap : infinityLaplacian ψ (y + x₀) = infinityLaplacian φ y := by
      simpa [ψ, add_assoc] using infinityLaplacian_comp_add_right φ (y + x₀) (-x₀)
    rwa [hlap] at h

/-- Scaling invariance of $|\Delta_\infty u| \le M$ on balls: if $|\Delta_\infty u| \le M$ on
$B_R(0)$, then $v(y) = A^{-1} u(R y)$ satisfies $|\Delta_\infty v| \le (R^4 / A^3) M$ on
$B_1(0)$. -/
@[category API, AMS 35]
theorem isInfLaplacianBoundedForcing_scale {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {R A M : ℝ} (hR : 0 < R) (hA : 0 < A)
    (hu : IsInfLaplacianBoundedForcing u (Metric.ball 0 R) M) :
    IsInfLaplacianBoundedForcing (fun y => A⁻¹ * u (R • y)) (Metric.ball 0 1)
      (R ^ 4 / A ^ 3 * M) := by
  have hmem : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, R • y ∈ Metric.ball 0 R := by
    intro y hy
    simp only [Metric.mem_ball, dist_zero_right] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    nlinarith
  have hcont_inv : Continuous (fun z : EuclideanSpace ℝ (Fin d) => R⁻¹ • z) :=
    continuous_id.const_smul R⁻¹
  have hlap_eq : ∀ (y : EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiffAt ℝ 2 φ y →
      infinityLaplacian (fun z => A * φ (R⁻¹ • z)) (R • y) =
        A ^ 3 * (R⁻¹) ^ 4 * infinityLaplacian φ y := by
    intro y φ hφ
    have hcomp_at : ContDiffAt ℝ 2 (fun z => φ (R⁻¹ • z)) (R • y) := by
      have h1 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) => R⁻¹ • z) (R • y) :=
        contDiffAt_id.const_smul R⁻¹
      have hφ' : ContDiffAt ℝ 2 φ (R⁻¹ • (R • y)) := by simpa [inv_smul_smul₀ hR.ne'] using hφ
      exact hφ'.comp (R • y) h1
    rw [infinityLaplacian_smul A (fun z => φ (R⁻¹ • z)) (R • y) hcomp_at]
    have hφ' : ContDiffAt ℝ 2 φ (R⁻¹ • (R • y)) := by simpa [inv_smul_smul₀ hR.ne'] using hφ
    have hsc := infinityLaplacian_comp_smul R⁻¹ φ (R • y) hφ'
    simp only [inv_smul_smul₀ hR.ne'] at hsc
    rw [hsc]
    ring
  refine ⟨?_, ?_⟩
  · intro y hy φ hφ hmax
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z => A * φ (R⁻¹ • z)
    have hψ_at : ContDiffAt ℝ 2 ψ (R • y) := by
      have h1 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) => R⁻¹ • z) (R • y) :=
        contDiffAt_id.const_smul R⁻¹
      have hφ' : ContDiffAt ℝ 2 φ (R⁻¹ • (R • y)) := by simpa [inv_smul_smul₀ hR.ne'] using hφ
      exact contDiffAt_const.mul (hφ'.comp (R • y) h1)
    have hmax_nhds : IsLocalMax ((fun w => A⁻¹ * u (R • w)) - φ) y :=
      hmax.isLocalMax (Metric.isOpen_ball.mem_nhds hy)
    have hmax' : IsLocalMaxOn (u - ψ) (Metric.ball 0 R) (R • y) := by
      have h1 : ∀ᶠ w in nhds (R⁻¹ • (R • y)),
          A⁻¹ * u (R • w) - φ w ≤ A⁻¹ * u (R • y) - φ y := by
        rw [inv_smul_smul₀ hR.ne']
        exact hmax_nhds
      have h2 := hcont_inv.continuousAt (x := R • y) |>.eventually h1
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [h2] with z hz
      simp only [ψ, Pi.sub_apply, inv_smul_smul₀ hR.ne']
      have h3 := mul_le_mul_of_nonneg_left hz hA.le
      rw [mul_sub, mul_sub, smul_inv_smul₀ hR.ne', mul_inv_cancel_left₀ hA.ne',
        mul_inv_cancel_left₀ hA.ne'] at h3
      exact h3
    have h := hu.1 (R • y) (hmem y hy) ψ hψ_at hmax'
    rw [hlap_eq y φ hφ] at h
    have hpos : 0 < A ^ 3 * (R⁻¹) ^ 4 := by positivity
    have hmul : -(R ^ 4 / A ^ 3 * M) * (A ^ 3 * (R⁻¹) ^ 4) = -M := by
      field_simp [hR.ne', hA.ne']
    nlinarith
  · intro y hy φ hφ hmin
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z => A * φ (R⁻¹ • z)
    have hψ_at : ContDiffAt ℝ 2 ψ (R • y) := by
      have h1 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) => R⁻¹ • z) (R • y) :=
        contDiffAt_id.const_smul R⁻¹
      have hφ' : ContDiffAt ℝ 2 φ (R⁻¹ • (R • y)) := by simpa [inv_smul_smul₀ hR.ne'] using hφ
      exact contDiffAt_const.mul (hφ'.comp (R • y) h1)
    have hmin_nhds : IsLocalMin ((fun w => A⁻¹ * u (R • w)) - φ) y :=
      hmin.isLocalMin (Metric.isOpen_ball.mem_nhds hy)
    have hmin' : IsLocalMinOn (u - ψ) (Metric.ball 0 R) (R • y) := by
      have h1 : ∀ᶠ w in nhds (R⁻¹ • (R • y)),
          A⁻¹ * u (R • y) - φ y ≤ A⁻¹ * u (R • w) - φ w := by
        rw [inv_smul_smul₀ hR.ne']
        exact hmin_nhds
      have h2 := hcont_inv.continuousAt (x := R • y) |>.eventually h1
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [h2] with z hz
      simp only [ψ, Pi.sub_apply, inv_smul_smul₀ hR.ne']
      have h3 := mul_le_mul_of_nonneg_left hz hA.le
      rw [mul_sub, mul_sub, smul_inv_smul₀ hR.ne', mul_inv_cancel_left₀ hA.ne',
        mul_inv_cancel_left₀ hA.ne'] at h3
      exact h3
    have h := hu.2 (R • y) (hmem y hy) ψ hψ_at hmin'
    rw [hlap_eq y φ hφ] at h
    have hpos : 0 < A ^ 3 * (R⁻¹) ^ 4 := by positivity
    have hmul : (R ^ 4 / A ^ 3 * M) * (A ^ 3 * (R⁻¹) ^ 4) = M := by
      field_simp [hR.ne', hA.ne']
    nlinarith

/-- For $u \in C^{1,\alpha}(E)$, the set of $\alpha$-Hölder difference quotients of $Du$ is bounded
above (so `holderSeminormOn` is a genuine finite supremum). -/
@[category API, AMS 35]
theorem IsC1AlphaOn.bddAbove_holderQuotients {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {α : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))} (hu : IsC1AlphaOn u α E) :
    BddAbove (holderQuotients (fderiv ℝ u) α E) := by
  obtain ⟨_, L, hL⟩ := hu
  refine ⟨L, ?_⟩
  rintro r ⟨x, hx, y, hy, hxy, rfl⟩
  have hdist : 0 < dist x y ^ α := Real.rpow_pos_of_pos (dist_pos.mpr hxy) α
  exact (div_le_iff₀ hdist).mpr (hL x hx y hy)

/-- For $u \in C^{1,\alpha}(B_r(x_0))$ with $\alpha > 0$ and $r > 0$, the gradient norm is bounded
above on $B_r(x_0)$ (so `supNormOn` is a genuine finite supremum). -/
@[category API, AMS 35]
theorem IsC1AlphaOn.bddAbove_derivNorm_ball {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {α r : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} (hα : 0 < α) (hr : 0 < r)
    (hu : IsC1AlphaOn u α (Metric.ball x₀ r)) :
    BddAbove ((fun x => ‖fderiv ℝ u x‖) '' Metric.ball x₀ r) := by
  obtain ⟨_, L, hL⟩ := hu
  refine ⟨‖fderiv ℝ u x₀‖ + max L 0 * r ^ α, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx₀ : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  have hdiff : ‖fderiv ℝ u x - fderiv ℝ u x₀‖ ≤ max L 0 * r ^ α := by
    calc ‖fderiv ℝ u x - fderiv ℝ u x₀‖
        ≤ L * dist x x₀ ^ α := hL x hx x₀ hx₀
      _ ≤ max L 0 * dist x x₀ ^ α :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg α)
      _ ≤ max L 0 * r ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (Metric.mem_ball.mp hx).le hα.le)
            (le_max_right _ _)
  have htri : ‖fderiv ℝ u x‖ ≤ ‖fderiv ℝ u x - fderiv ℝ u x₀‖ + ‖fderiv ℝ u x₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (fderiv ℝ u x - fderiv ℝ u x₀) (fderiv ℝ u x₀)
  linarith

/-- Adding a constant leaves `oscillation` unchanged on a nonempty bounded set. -/
@[category API, AMS 35]
theorem oscillation_add_const {X : Type*} (u : X → ℝ) (c : ℝ) {E : Set X}
    (hne : E.Nonempty) (hbdd : Bornology.IsBounded (u '' E)) :
    oscillation (fun x => u x + c) E = oscillation u E := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
  have hR_ge : ∀ y ∈ u '' E, -R ≤ y := fun y hy => by
    have := Metric.mem_closedBall.mp (hR hy)
    rw [Real.dist_eq, sub_zero] at this
    linarith [(abs_le.mp this).1]
  have hR_le : ∀ y ∈ u '' E, y ≤ R := fun y hy => by
    have := Metric.mem_closedBall.mp (hR hy)
    rw [Real.dist_eq, sub_zero] at this
    exact (abs_le.mp this).2
  have hbl : BddBelow (u '' E) := ⟨-R, hR_ge⟩
  have hbu : BddAbove (u '' E) := ⟨R, hR_le⟩
  have hne' : (u '' E).Nonempty := hne.image u
  have hne_c : ((fun x => u x + c) '' E).Nonempty := hne.image _
  have hbu_c : BddAbove ((fun x => u x + c) '' E) :=
    ⟨R + c, by rintro _ ⟨x, hx, rfl⟩; linarith [hR_le _ (Set.mem_image_of_mem u hx)]⟩
  have hbl_c : BddBelow ((fun x => u x + c) '' E) :=
    ⟨-R + c, by rintro _ ⟨x, hx, rfl⟩; linarith [hR_ge _ (Set.mem_image_of_mem u hx)]⟩
  have hsup : sSup ((fun x => u x + c) '' E) = sSup (u '' E) + c := by
    apply le_antisymm
    · exact csSup_le hne_c (by
        rintro _ ⟨x, hx, rfl⟩; linarith [le_csSup hbu (Set.mem_image_of_mem u hx)])
    · have h1 : sSup (u '' E) ≤ sSup ((fun x => u x + c) '' E) - c :=
        csSup_le hne' (by
          rintro _ ⟨x, hx, rfl⟩
          linarith [le_csSup hbu_c (Set.mem_image_of_mem (fun x => u x + c) hx)])
      linarith
  have hinf : sInf ((fun x => u x + c) '' E) = sInf (u '' E) + c := by
    apply le_antisymm
    · have h1 : sInf ((fun x => u x + c) '' E) - c ≤ sInf (u '' E) :=
        le_csInf hne' (by
          rintro _ ⟨x, hx, rfl⟩
          linarith [csInf_le hbl_c (Set.mem_image_of_mem (fun x => u x + c) hx)])
      linarith
    · exact le_csInf hne_c (by
        rintro _ ⟨x, hx, rfl⟩; linarith [csInf_le hbl (Set.mem_image_of_mem u hx)])
  simp only [oscillation, hsup, hinf]
  ring

/-- The oscillation of a bounded function on a nonempty set is nonnegative. -/
@[category API, AMS 35]
theorem oscillation_nonneg {X : Type*} (u : X → ℝ) {E : Set X}
    (hne : E.Nonempty) (hbdd : Bornology.IsBounded (u '' E)) :
    0 ≤ oscillation u E := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
  have hbl : BddBelow (u '' E) := ⟨-R, fun y hy => by
    have := Metric.mem_closedBall.mp (hR hy)
    rw [Real.dist_eq, sub_zero] at this
    linarith [(abs_le.mp this).1]⟩
  have hbu : BddAbove (u '' E) := ⟨R, fun y hy => by
    have := Metric.mem_closedBall.mp (hR hy)
    rw [Real.dist_eq, sub_zero] at this
    exact (abs_le.mp this).2⟩
  obtain ⟨x, hx⟩ := hne
  have h1 := csInf_le hbl (Set.mem_image_of_mem u hx)
  have h2 := le_csSup hbu (Set.mem_image_of_mem u hx)
  unfold oscillation
  linarith

/-- The Hölder seminorm of a constant function is zero. -/
@[category API, AMS 35]
theorem holderSeminormOn_const {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    (c : F) (α : ℝ) (E : Set X) :
    holderSeminormOn (fun _ => c) α E = 0 := by
  simp only [holderSeminormOn, holderQuotients, sub_self, norm_zero, zero_div]
  by_cases h : ∃ x ∈ E, ∃ y ∈ E, x ≠ y
  · have hset : { r : ℝ | ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ r = 0 } = {0} := by
      ext r
      constructor
      · rintro ⟨_, _, _, _, _, rfl⟩; rfl
      · rintro rfl; obtain ⟨x, hx, y, hy, hxy⟩ := h; exact ⟨x, hx, y, hy, hxy, rfl⟩
    rw [hset, csSup_singleton]
  · have hset : { r : ℝ | ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ r = 0 } = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, y, hy, hxy, _⟩; exact h ⟨x, hx, y, hy, hxy⟩
    rw [hset, Real.sSup_empty]

/-- The supremum norm of a constant function on a nonempty set equals the norm of the constant. -/
@[category API, AMS 35]
theorem supNormOn_const {X F : Type*} [Norm F] (c : F) {E : Set X} (hne : E.Nonempty) :
    supNormOn (fun _ => c) E = ‖c‖ := by
  have himg : (fun _ : X => ‖c‖) '' E = {‖c‖} := by
    ext r
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, rfl⟩
  simp [supNormOn, himg]

/-! ### Tests and sanity checks -/

/-- Affine functions are infinity-harmonic, belong to $C^{1,\alpha}$ for every $\alpha > 0$,
have constant derivative norm $\|L\|$, and zero Hölder gradient seminorm. -/
@[category test, AMS 35]
theorem affine_isInfHarmonic_and_c1_alpha {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c R α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hR : 0 < R) :
    IsInfHarmonic (fun y => L y + c) (Metric.ball x₀ R) ∧
      IsC1AlphaOn (fun y => L y + c) α (Metric.ball x₀ (R / 2)) ∧
      supNormOn (fderiv ℝ (fun y => L y + c)) (Metric.ball x₀ (R / 2)) = ‖L‖ ∧
      holderSeminormOn (fderiv ℝ (fun y => L y + c)) α (Metric.ball x₀ (R / 2)) = 0 := by
  have hfd : fderiv ℝ (fun y => L y + c) = fun _ => L := by
    funext y
    rw [fderiv_add_const]
    exact L.hasFDerivAt.fderiv
  refine ⟨isInfHarmonic_affine L c Metric.isOpen_ball, ?_, ?_, ?_⟩
  · refine ⟨(L.contDiff.add contDiff_const).contDiffOn, 0, fun x _ y _ => ?_⟩
    simp
  · rw [hfd]
    exact supNormOn_const L ⟨x₀, Metric.mem_ball_self (by linarith)⟩
  · rw [hfd]
    exact holderSeminormOn_const L α (Metric.ball x₀ (R / 2))

/-- The quadratic function $u(x) = \frac{1}{2}\|x\|^2$ has $\Delta_\infty u(x) = \|x\|^2$, and
hence satisfies $|\Delta_\infty u| \le 1$ in the viscosity sense on the unit ball $B_1(0)$. -/
@[category test, AMS 35]
theorem norm_sq_half_isInfLaplacianBoundedForcing (d : ℕ) :
    (∀ x : EuclideanSpace ℝ (Fin d),
      infinityLaplacian (fun y => (1 / 2 : ℝ) * ‖y‖ ^ 2) x = ‖x‖ ^ 2) ∧
      IsInfLaplacianBoundedForcing
        (fun y : EuclideanSpace ℝ (Fin d) => (1 / 2 : ℝ) * ‖y‖ ^ 2) (Metric.ball 0 1) 1 := by
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun y => (1 / 2 : ℝ) * ‖y‖ ^ 2
  have hsq : u = fun y => (1 / 2 : ℝ) * inner ℝ y y := by
    ext y; simp [u]
  have hfd : fderiv ℝ u = fun y => InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) y := by
    funext y
    rw [hsq]
    have hin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => (1 / 2 : ℝ) * inner ℝ z z) _ y :=
      ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).const_mul (1 / 2 : ℝ)
    rw [hin.fderiv]
    ext v
    simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    ring
  have hlap : ∀ x : EuclideanSpace ℝ (Fin d), infinityLaplacian u x = ‖x‖ ^ 2 := by
    intro x
    have hgrad : gradient u x = x := by
      simp [gradient, hfd]
    have h2 : fderiv ℝ (fderiv ℝ u) x =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap := by
      rw [hfd]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap
        |>.hasFDerivAt.fderiv
    simp [infinityLaplacian, hgrad, h2, InnerProductSpace.toDual_apply_apply]
  refine ⟨hlap, isInfLaplacianBoundedForcing_of_contDiffOn Metric.isOpen_ball ?_ ?_⟩
  · change ContDiffOn ℝ 2 u (Metric.ball 0 1)
    rw [hsq]
    exact (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)).contDiffOn
  · intro x hx
    change |infinityLaplacian u x| ≤ 1
    rw [hlap, abs_of_nonneg (sq_nonneg ‖x‖)]
    have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    nlinarith [norm_nonneg x]

/-- Any function agreeing with $t \mapsto |t|^{4/3}$ along the first coordinate axis cannot belong
to $C^{1,\alpha}(B_{1/2}(0))$ for $\alpha > 1/3$. -/
@[category API, AMS 35]
theorem not_isC1AlphaOn_of_axis_four_thirds {d : ℕ} (hd : 1 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ} (hα : 1 / 3 < α)
    (haxis : ∀ t : ℝ, u (t • EuclideanSpace.single ⟨0, by omega⟩ 1) = |t| ^ ((4 : ℝ) / 3)) :
    ¬ IsC1AlphaOn u α (Metric.ball 0 (1 / 2)) := by
  intro ⟨hcd, L, hL⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  have hmem : ∀ t : ℝ, 0 ≤ t → t < 1 / 2 →
      t • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
    intro t ht0 ht
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg ht0]
    exact ht
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 (1 / 2) :=
    Metric.mem_ball_self (by norm_num)
  have hdiff_at : ∀ t : ℝ, 0 ≤ t → t < 1 / 2 → DifferentiableAt ℝ u (t • e₀) := fun t ht0 ht =>
    (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (hmem t ht0 ht))).differentiableAt (by decide)
  have hderiv_axis : ∀ t : ℝ, 0 ≤ t → t < 1 / 2 →
      HasDerivAt (fun s : ℝ => |s| ^ ((4 : ℝ) / 3)) (fderiv ℝ u (t • e₀) e₀) t := by
    intro t ht0 ht
    have hcomp := (hdiff_at t ht0 ht).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const e₀)
    have hfun : (fun s : ℝ => u (s • e₀)) = fun s => |s| ^ ((4 : ℝ) / 3) := funext haxis
    simpa [Function.comp_def, hfun] using hcomp
  have hderiv_zero : fderiv ℝ u 0 e₀ = 0 := by
    have h1 := hderiv_axis 0 le_rfl (by norm_num)
    simp only [zero_smul] at h1
    have h2 : HasDerivAt (fun s : ℝ => |s| ^ ((4 : ℝ) / 3)) 0 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hfn :
          (fun s : ℝ => s⁻¹ • (|0 + s| ^ ((4 : ℝ) / 3) - |0| ^ ((4 : ℝ) / 3))) =ᶠ[nhdsWithin 0 {0}ᶜ]
            fun s => (if 0 ≤ s then (1 : ℝ) else -1) * |s| ^ ((1 : ℝ) / 3) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs0 : s ≠ 0 := hs
        have hpow : |s| ^ ((4 : ℝ) / 3) = |s| * |s| ^ ((1 : ℝ) / 3) := by
          rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num,
            Real.rpow_add (abs_pos.mpr hs0), Real.rpow_one]
        simp only [zero_add, abs_zero, Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0), sub_zero,
          smul_eq_mul, hpow]
        split_ifs with hpos
        · rw [abs_of_nonneg hpos]; field_simp [hs0]
        · push Not at hpos; rw [abs_of_neg hpos]; field_simp [hs0]
      refine Filter.Tendsto.congr' hfn.symm ?_
      have hlim : Filter.Tendsto (fun s : ℝ => |s| ^ ((1 : ℝ) / 3))
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have hcont : Continuous (fun s : ℝ => |s| ^ ((1 : ℝ) / 3)) :=
          continuous_abs.rpow_const fun _ => Or.inr (by norm_num)
        simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 3 ≠ 0)] using
          (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' (a := fun s => |s| ^ ((1 : ℝ) / 3)) ?_ hlim
      filter_upwards with s
      split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)]
    exact h1.unique h2
  have hderiv_pos : ∀ t : ℝ, 0 < t → t < 1 / 2 →
      fderiv ℝ u (t • e₀) e₀ = (4 / 3 : ℝ) * t ^ ((1 : ℝ) / 3) := by
    intro t ht0 ht
    have h1 := hderiv_axis t ht0.le ht
    have h2 : HasDerivAt (fun s : ℝ => |s| ^ ((4 : ℝ) / 3))
        ((4 / 3 : ℝ) * t ^ ((1 : ℝ) / 3)) t := by
      have heq : (fun s : ℝ => |s| ^ ((4 : ℝ) / 3)) =ᶠ[nhds t] fun s => s ^ ((4 : ℝ) / 3) := by
        filter_upwards [Ioi_mem_nhds ht0] with s hs
        rw [abs_of_pos hs]
      have hr := Real.hasDerivAt_rpow_const (p := (4 : ℝ) / 3) (Or.inl ht0.ne')
      have hr' : HasDerivAt (fun s : ℝ => s ^ ((4 : ℝ) / 3))
          ((4 / 3 : ℝ) * t ^ ((1 : ℝ) / 3)) t := by
        simpa [show (4 : ℝ) / 3 - 1 = 1 / 3 by norm_num] using hr
      exact hr'.congr_of_eventuallyEq heq
    exact h1.unique h2
  have hineq : ∀ t : ℝ, 0 < t → t < 1 / 2 → (4 / 3 : ℝ) ≤ L * t ^ (α - 1 / 3) := by
    intro t ht0 ht
    have hbound := hL (t • e₀) (hmem t ht0.le ht) 0 h0_mem
    have hdist : dist (t • e₀) 0 = t := by
      simp [dist_zero_right, norm_smul, he₀_norm, Real.norm_of_nonneg ht0.le]
    rw [hdist] at hbound
    have heval : (4 / 3 : ℝ) * t ^ ((1 : ℝ) / 3) ≤ ‖fderiv ℝ u (t • e₀) - fderiv ℝ u 0‖ := by
      have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ u (t • e₀) - fderiv ℝ u 0) e₀
      rw [he₀_norm, mul_one, sub_apply, hderiv_pos t ht0 ht, hderiv_zero,
        sub_zero, Real.norm_of_nonneg (by positivity)] at h1
      exact h1
    have hcomb : (4 / 3 : ℝ) * t ^ ((1 : ℝ) / 3) ≤ L * t ^ α := le_trans heval hbound
    have htp : 0 < t ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos ht0 _
    have hsplit : t ^ α = t ^ (α - 1 / 3) * t ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add ht0]
      ring_nf
    rw [hsplit] at hcomb
    nlinarith
  have hlim0 : Filter.Tendsto (fun t : ℝ => L * t ^ (α - 1 / 3))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun t : ℝ => L * t ^ (α - 1 / 3)) :=
      continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by linarith))
    have h0 : L * (0 : ℝ) ^ (α - 1 / 3) = 0 := by
      rw [Real.zero_rpow (by linarith), mul_zero]
    have h1 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [h0] at h1
    exact h1
  have hev_small : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), L * t ^ (α - 1 / 3) < 4 / 3 :=
    hlim0.eventually (Iio_mem_nhds (by norm_num))
  have hev_lt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  obtain ⟨t, ht_small, ht_lt, ht_pos⟩ :=
    (hev_small.and (hev_lt.and self_mem_nhdsWithin)).exists
  linarith [hineq t ht_pos ht_lt]

/-- Aronsson's function $u(x) = |x_0|^{4/3} - |x_1|^{4/3}$ fails to belong to
$C^{1,\alpha}(B_{1/2}(0))$ for every $\alpha > 1/3$. -/
@[category test, AMS 35]
theorem not_isC1AlphaOn_aronsson (d : ℕ) (hd : 2 ≤ d) {α : ℝ} (hα : 1 / 3 < α) :
    ¬ IsC1AlphaOn (aronssonFun hd) α (Metric.ball 0 (1 / 2)) := by
  apply not_isC1AlphaOn_of_axis_four_thirds (by omega) hα
  intro t
  simp [aronssonFun, EuclideanSpace.single,
    Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0)]

/-- The bounded-forcing barrier $u(x) = |x_0|^{4/3}$ from Issue #7198 fails to belong to
$C^{1,\alpha}(B_{1/2}(0))$ for every $\alpha > 1/3$. -/
@[category test, AMS 35]
theorem not_isC1AlphaOn_abs_pow_four_thirds (d : ℕ) (hd : 1 ≤ d) {α : ℝ} (hα : 1 / 3 < α) :
    ¬ IsC1AlphaOn (fun x : EuclideanSpace ℝ (Fin d) => |x ⟨0, by omega⟩| ^ ((4 : ℝ) / 3))
      α (Metric.ball 0 (1 / 2)) := by
  apply not_isC1AlphaOn_of_axis_four_thirds hd hα
  intro t
  simp [EuclideanSpace.single]

end InfinityLaplacianRegularity
