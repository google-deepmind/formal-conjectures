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
public import FormalConjectures.Millennium.NavierStokes

/-!
# Global Regularity of Smooth Solutions to the 3D Incompressible Euler Equations

This file formalizes the global regularity problem for smooth solutions to the incompressible
Euler equations in three spatial dimensions:
$$\frac{\partial u}{\partial t} + (u \cdot \nabla) u + \nabla p = 0, \qquad \nabla \cdot u = 0,
\qquad u(x, 0) = u_0(x).$$

While the definitions are formulated in arbitrary spatial dimension $n$, the central 3D
problem asks whether every smooth, divergence-free initial velocity field $u_0$ (either
rapidly decaying with finite kinetic energy on $\mathbb{R}^3$, or 1-periodic on the 3-torus
$\mathbb{R}^3 / \mathbb{Z}^3$) admits a global smooth solution $(u, p)$ on $[0, \infty)$.
In two spatial dimensions, the absence of vortex stretching ensures global regularity for
smooth data (Wolibner 1933, Hölder 1933).

On $\mathbb{R}^3$, OpenAI (September 2026) disproved global smooth finite-energy existence by
constructing compactly supported, smooth, divergence-free initial data whose unforced 3D Euler
solution develops a finite-time singularity, with a Lean 4 formalization in
`openai/NavierStokesAndEuler` (`ComparatorChallenges/Euler.lean`, proof in
`Euler/Solution.lean`). On the 3-torus
$\mathbb{R}^3 / \mathbb{Z}^3$, Alpöge, Buckmaster, and Coiculescu (November 2026,
`arXiv:2611.26772`) claim finite-time blowup for smooth periodic initial data; the periodic
statement is kept `research open` here pending peer review.

## References
- [Wikipedia, List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Analysis)
  and [Formal Conjectures issue #3483](https://github.com/google-deepmind/formal-conjectures/issues/3483)
- [Wikipedia, Euler equations (fluid dynamics)](https://en.wikipedia.org/wiki/Euler_equations_%28fluid_dynamics%29)
- [OpenAI (2026), *Finite time blowup for the Euler equation*](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf)
  and pinned Lean 4 formalization
  ([`ComparatorChallenges/Euler.lean`](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/ComparatorChallenges/Euler.lean),
  [`Euler/Solution.lean`](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/Euler/Solution.lean))
- [Alpöge, Buckmaster, and Coiculescu (2026), *Finite-Time Singularity Formation for the Three-Dimensional Euler Equations*](https://arxiv.org/abs/2611.26772)
- [Wolibner (1933), *Un théorème sur l'existence du mouvement plan d'un fluide parfait, homogène, incompressible, pendant un temps infiniment long*](https://doi.org/10.1007/BF01474610)
- [Hölder (1933), *Über die unbeschränkte Fortsetzbarkeit einer stetigen ebenen Bewegung in einer unbegrenzten inkompressiblen Flüssigkeit*](https://doi.org/10.1007/BF01474611)
- [Beale, Kato, and Majda (1984), *Remarks on the breakdown of smooth solutions for the 3-D Euler equations*](https://doi.org/10.1007/BF01212349)
- [Majda and Bertozzi (2002), *Vorticity and Incompressible Flow*](https://doi.org/10.1017/CBO9780511613203)

## Main Theorems

- `euler_existence_and_smoothness_R3`: Disproof of global existence and smoothness on $\mathbb{R}^3$ (solved)
- `euler_existence_and_smoothness_periodic`: Global existence and smoothness on $\mathbb{R}^3/\mathbb{Z}^3$ (open)
- `euler_existence_and_smoothness_R2`: Global existence and smoothness on $\mathbb{R}^2$ (solved)
- `euler_existence_and_smoothness_periodic_2D`: Global existence and smoothness on $\mathbb{R}^2/\mathbb{Z}^2$ (solved)

## Variable conventions

Matching `FormalConjectures.Millennium.NavierStokes`, we denote the initial velocity by
`u₀ : ℝ^n → ℝ^n`, the solution velocity by `u : ℝ^n → ℝ → ℝ^n`, and the scalar pressure by
`p : ℝ^n → ℝ → ℝ`, using the curried argument order `u x t` and `p x t` with position before
time. Because the equations are posed on the closed time half-line $t \ge 0$, the time
derivative is encoded using `derivWithin` relative to `Set.Ici 0`.
-/

@[expose] public section

open ContDiff Set InnerProductSpace MeasureTheory EuclideanGeometry NavierStokes

namespace EulerEquations

variable {n : ℕ}

/--
A smooth global solution $(u, p)$ to the incompressible Euler equations in $n$-dimensional space
with initial velocity $u_0$.

This structure captures the core requirements for a classical global solution:
1. Momentum balance: $\partial_t u + (u \cdot \nabla) u + \nabla p = 0$ on $\mathbb{R}^n \times [0, \infty)$
2. Incompressibility: $\nabla \cdot u = 0$ on $\mathbb{R}^n \times [0, \infty)$
3. Initial condition: $u(x, 0) = u_0(x)$ for all $x \in \mathbb{R}^n$
4. Smoothness: $u, p \in C^\infty(\mathbb{R}^n \times [0, \infty))$
-/
structure EulerExistenceAndSmoothness
    (u₀ : ℝ^n → ℝ^n) (u : ℝ^n → ℝ → ℝ^n) (p : ℝ^n → ℝ → ℝ) : Prop where
  /-- The incompressible Euler momentum equation:
  $\partial_t u + (u \cdot \nabla) u + \nabla p = 0$ for all $x \in \mathbb{R}^n$ and $t \ge 0$. -/
  euler : ∀ x, ∀ t ≥ 0,
    derivWithin (u x ·) (Set.Ici 0) t + fderiv ℝ (u · t) x (u x t) + gradient (p · t) x = 0
  /-- Incompressibility constraint: $\nabla \cdot u(\cdot, t) = 0$ for all $x$ and $t \ge 0$. -/
  div_free : ∀ x, ∀ t ≥ 0, ∇⬝ (u · t) x = 0
  /-- Initial condition: $u(x, 0) = u_0(x)$ for all $x \in \mathbb{R}^n$. -/
  initial_condition : ∀ x, u x 0 = u₀ x
  /-- The velocity field is smooth ($C^\infty$) on $\mathbb{R}^n \times [0, \infty)$. -/
  velocity_smooth : ContDiffOn ℝ ∞ (↿u) (Set.univ ×ˢ Set.Ici 0)
  /-- The pressure field is smooth ($C^\infty$) on $\mathbb{R}^n \times [0, \infty)$. -/
  pressure_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)

/--
A global smooth finite-energy solution to the incompressible Euler equations on $\mathbb{R}^n$.

In addition to the core solution properties, the velocity is square-integrable at every time
$t \ge 0$ and its kinetic energy $\int_{\mathbb{R}^n} \lVert u(x, t) \rVert^2 \, dx$ remains
uniformly bounded for all $t \ge 0$.
-/
structure EulerExistenceAndSmoothnessRn
    (u₀ : ℝ^n → ℝ^n) (u : ℝ^n → ℝ → ℝ^n) (p : ℝ^n → ℝ → ℝ) : Prop
  extends EulerExistenceAndSmoothness u₀ u p where
  /-- The velocity is square-integrable at each time $t \ge 0$. -/
  integrable : ∀ t ≥ 0, MemLp (‖u · t‖) 2
  /-- The kinetic energy $\int_{\mathbb{R}^n} \lVert u(x, t) \rVert^2 \, dx$ remains uniformly
  bounded for all $t \ge 0$. -/
  globally_bounded_energy : ∃ E, ∀ t ≥ 0, (∫ x : ℝ^n, ‖u x t‖ ^ 2) < E

/--
A global smooth 1-periodic solution to the incompressible Euler equations on the $n$-torus
$\mathbb{R}^n / \mathbb{Z}^n$.

Both the velocity and the pressure are required to be 1-periodic in each spatial coordinate
for all times $t \ge 0$.
-/
structure EulerExistenceAndSmoothnessPeriodic
    (u₀ : ℝ^n → ℝ^n) (u : ℝ^n → ℝ → ℝ^n) (p : ℝ^n → ℝ → ℝ) : Prop
  extends EulerExistenceAndSmoothness u₀ u p where
  /-- The velocity is 1-periodic in space for all times $t \ge 0$. -/
  isOnePeriodic_velocity : ∀ t ≥ 0, IsOnePeriodic (u · t)
  /-- The pressure is 1-periodic in space for all times $t \ge 0$. -/
  isOnePeriodic_pressure : ∀ t ≥ 0, IsOnePeriodic (p · t)

/-- An incompressible Euler solution is equivalent to an unforced Navier–Stokes solution
with zero viscosity ($\nu = 0$). -/
@[category API, AMS 35 76]
theorem eulerExistenceAndSmoothness_iff_navierStokes_zero
    {u₀ : ℝ^n → ℝ^n} {u : ℝ^n → ℝ → ℝ^n} {p : ℝ^n → ℝ → ℝ} :
    EulerExistenceAndSmoothness u₀ u p ↔
      NavierStokesExistenceAndSmoothness 0 u₀ 0 u p := by
  constructor <;> intro h <;>
    refine ⟨fun x t ht => ?_, h.div_free, h.initial_condition,
      h.velocity_smooth, h.pressure_smooth⟩
  · have he := h.euler x t ht
    simp only [zero_smul, Pi.zero_apply, add_zero, zero_sub]
    exact eq_neg_of_add_eq_zero_left he
  · have hn := h.navier_stokes x t ht
    simp only [zero_smul, Pi.zero_apply, add_zero, zero_sub] at hn
    rw [hn, neg_add_cancel]

/-- A finite-energy incompressible Euler solution on $\mathbb{R}^n$ is equivalent to an unforced
finite-energy Navier–Stokes solution with $\nu = 0$. -/
@[category API, AMS 35 76]
theorem eulerExistenceAndSmoothnessRn_iff_navierStokes_zero
    {u₀ : ℝ^n → ℝ^n} {u : ℝ^n → ℝ → ℝ^n} {p : ℝ^n → ℝ → ℝ} :
    EulerExistenceAndSmoothnessRn u₀ u p ↔
      NavierStokesExistenceAndSmoothnessRn 0 u₀ 0 u p := by
  constructor <;> intro h
  · exact ⟨eulerExistenceAndSmoothness_iff_navierStokes_zero.mp h.toEulerExistenceAndSmoothness,
      h.integrable, h.globally_bounded_energy⟩
  · exact ⟨eulerExistenceAndSmoothness_iff_navierStokes_zero.mpr
      h.toNavierStokesExistenceAndSmoothness, h.integrable, h.globally_bounded_energy⟩

/-- A 1-periodic incompressible Euler solution on $\mathbb{R}^n / \mathbb{Z}^n$ is equivalent to
an unforced 1-periodic Navier–Stokes solution with $\nu = 0$. -/
@[category API, AMS 35 76]
theorem eulerExistenceAndSmoothnessPeriodic_iff_navierStokes_zero
    {u₀ : ℝ^n → ℝ^n} {u : ℝ^n → ℝ → ℝ^n} {p : ℝ^n → ℝ → ℝ} :
    EulerExistenceAndSmoothnessPeriodic u₀ u p ↔
      NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 u p := by
  constructor <;> intro h
  · exact ⟨eulerExistenceAndSmoothness_iff_navierStokes_zero.mp h.toEulerExistenceAndSmoothness,
      h.isOnePeriodic_velocity, h.isOnePeriodic_pressure⟩
  · exact ⟨eulerExistenceAndSmoothness_iff_navierStokes_zero.mpr
      h.toNavierStokesExistenceAndSmoothness, h.isOnePeriodic_velocity, h.isOnePeriodic_pressure⟩

/-- Adding a smooth function of time $q(t)$ to the pressure preserves solutions of the
incompressible Euler equations. -/
@[category API, AMS 35 76]
theorem EulerExistenceAndSmoothness.add_pressure_of_time
    {u₀ : ℝ^n → ℝ^n} {u : ℝ^n → ℝ → ℝ^n} {p : ℝ^n → ℝ → ℝ}
    (h : EulerExistenceAndSmoothness u₀ u p)
    (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) :
    EulerExistenceAndSmoothness u₀ u (fun x t => p x t + q t) where
  euler x t ht := by
    simpa only [gradient, fderiv_add_const] using h.euler x t ht
  div_free := h.div_free
  initial_condition := h.initial_condition
  velocity_smooth := h.velocity_smooth
  pressure_smooth := h.pressure_smooth.add (hq.comp contDiff_snd).contDiffOn

/-- Adding a smooth function of time $q(t)$ to the pressure preserves finite-energy Euler
solutions on $\mathbb{R}^n$. -/
@[category API, AMS 35 76]
theorem EulerExistenceAndSmoothnessRn.add_pressure_of_time
    {u₀ : ℝ^n → ℝ^n} {u : ℝ^n → ℝ → ℝ^n} {p : ℝ^n → ℝ → ℝ}
    (h : EulerExistenceAndSmoothnessRn u₀ u p)
    (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) :
    EulerExistenceAndSmoothnessRn u₀ u (fun x t => p x t + q t) where
  toEulerExistenceAndSmoothness := h.toEulerExistenceAndSmoothness.add_pressure_of_time q hq
  integrable := h.integrable
  globally_bounded_energy := h.globally_bounded_energy

/-- Adding a smooth function of time $q(t)$ to the pressure preserves 1-periodic Euler
solutions on $\mathbb{R}^n / \mathbb{Z}^n$. -/
@[category API, AMS 35 76]
theorem EulerExistenceAndSmoothnessPeriodic.add_pressure_of_time
    {u₀ : ℝ^n → ℝ^n} {u : ℝ^n → ℝ → ℝ^n} {p : ℝ^n → ℝ → ℝ}
    (h : EulerExistenceAndSmoothnessPeriodic u₀ u p)
    (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) :
    EulerExistenceAndSmoothnessPeriodic u₀ u (fun x t => p x t + q t) where
  toEulerExistenceAndSmoothness := h.toEulerExistenceAndSmoothness.add_pressure_of_time q hq
  isOnePeriodic_velocity := h.isOnePeriodic_velocity
  isOnePeriodic_pressure t ht x i :=
    congrArg (· + q t) (h.isOnePeriodic_pressure t ht x i)

/-- Time-translation invariance: shifting a global smooth Euler solution forward by $\tau \ge 0$
yields a global smooth Euler solution starting from $u(\cdot, \tau)$. -/
@[category API, AMS 35 76]
theorem EulerExistenceAndSmoothness.time_shift
    {u₀ : ℝ^n → ℝ^n} {u : ℝ^n → ℝ → ℝ^n} {p : ℝ^n → ℝ → ℝ}
    (h : EulerExistenceAndSmoothness u₀ u p) {τ : ℝ} (hτ : 0 ≤ τ) :
    EulerExistenceAndSmoothness (fun x => u x τ)
      (fun x t => u x (t + τ)) (fun x t => p x (t + τ)) where
  euler x t ht := by
    have htτ : 0 ≤ t + τ := add_nonneg ht hτ
    have hdiff_u : DifferentiableWithinAt ℝ (u x ·) (Set.Ici 0) (t + τ) := by
      have hcd : ContDiffOn ℝ ∞ (fun s : ℝ => (↿u) (x, s)) (Set.Ici 0) :=
        h.velocity_smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs => ⟨trivial, hs⟩)
      exact hcd.differentiableOn (by simp) (t + τ) htτ
    have hderiv_eq : derivWithin (fun s => u x (s + τ)) (Set.Ici 0) t =
        derivWithin (u x ·) (Set.Ici 0) (t + τ) := by
      have h1 : HasDerivWithinAt (u x ·) (derivWithin (u x ·) (Set.Ici 0) (t + τ))
          (Set.Ici 0) (t + τ) := hdiff_u.hasDerivWithinAt
      have h2 : HasDerivWithinAt (fun s : ℝ => s + τ) 1 (Set.Ici 0) t :=
        (hasDerivWithinAt_id t (Set.Ici 0)).add_const τ
      have hmaps : Set.MapsTo (fun s : ℝ => s + τ) (Set.Ici 0) (Set.Ici 0) :=
        fun s hs => add_nonneg hs hτ
      simpa [Function.comp_def] using (h1.scomp t h2 hmaps).derivWithin (uniqueDiffOn_Ici 0 t ht)
    rw [hderiv_eq]
    exact h.euler x (t + τ) htτ
  div_free x t ht := h.div_free x (t + τ) (add_nonneg ht hτ)
  initial_condition x := by simp
  velocity_smooth :=
    h.velocity_smooth.comp (contDiffOn_fst.prodMk (contDiffOn_snd.add contDiffOn_const))
      (fun ⟨_, t⟩ ⟨_, ht⟩ => ⟨trivial, add_nonneg ht hτ⟩)
  pressure_smooth :=
    h.pressure_smooth.comp (contDiffOn_fst.prodMk (contDiffOn_snd.add contDiffOn_const))
      (fun ⟨_, t⟩ ⟨_, ht⟩ => ⟨trivial, add_nonneg ht hτ⟩)

/-- A constant velocity and constant pressure form a global smooth 1-periodic solution to the
incompressible Euler equations. -/
@[category API, AMS 35 76]
theorem EulerExistenceAndSmoothnessPeriodic.const_solution (c : ℝ^n) (p₀ : ℝ) :
    EulerExistenceAndSmoothnessPeriodic (fun _ => c) (fun _ _ => c) (fun _ _ => p₀) :=
  eulerExistenceAndSmoothnessPeriodic_iff_navierStokes_zero.mpr
    (NavierStokesExistenceAndSmoothnessPeriodic.const_solution 0 c p₀)

/-- Zero velocity and constant pressure form a global smooth finite-energy solution to the
incompressible Euler equations on $\mathbb{R}^n$. -/
@[category API, AMS 35 76]
theorem EulerExistenceAndSmoothnessRn.zero_solution (p₀ : ℝ) :
    EulerExistenceAndSmoothnessRn (0 : ℝ^n → ℝ^n) (fun _ _ => 0) (fun _ _ => p₀) where
  euler x t _ := by simp [gradient_fun_const]
  div_free x _ _ := divergence_zero x
  initial_condition _ := rfl
  velocity_smooth := contDiff_const.contDiffOn
  pressure_smooth := contDiff_const.contDiffOn
  integrable _ _ := by simp
  globally_bounded_energy := ⟨1, fun _ _ => by simp⟩

/-- A steady parallel shear flow $u(x, t) = g(x_j) e_i$ ($i \neq j$) with smooth 1-periodic
profile $g : \mathbb{R} \to \mathbb{R}$ and zero pressure is a global smooth 1-periodic
solution to the incompressible Euler equations. -/
@[category API, AMS 35 76]
theorem EulerExistenceAndSmoothnessPeriodic.shear_flow_solution
    {i j : Fin n} (hij : i ≠ j) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg_per : ∀ s, g (s + 1) = g s) :
    EulerExistenceAndSmoothnessPeriodic
      (fun x : ℝ^n => g (x j) • EuclideanSpace.single i (1 : ℝ))
      (fun x _ => g (x j) • EuclideanSpace.single i (1 : ℝ))
      (fun _ _ => 0) := by
  let L : ℝ^n →L[ℝ] ℝ := EuclideanSpace.proj j
  have hfderiv : ∀ x : ℝ^n,
      fderiv ℝ (fun y : ℝ^n => g (y j) • EuclideanSpace.single i (1 : ℝ)) x =
        (deriv g (x j) • L).smulRight (EuclideanSpace.single i (1 : ℝ)) := fun x => by
    simpa only [Function.comp_apply, L, EuclideanSpace.proj, PiLp.proj_apply] using
      (((hg.differentiable (by simp) (x j)).hasDerivAt.comp_hasFDerivAt x
        L.hasFDerivAt).smul_const (EuclideanSpace.single i (1 : ℝ))).fderiv
  refine ⟨⟨fun x _ _ => ?_, fun x _ _ => ?_, fun _ => rfl, ?_, contDiff_const.contDiffOn⟩,
    fun _ _ x k => ?_, fun _ _ _ _ => rfl⟩
  · simp [hfderiv x, L, hij.symm, gradient_fun_const]
  · rw [divergence, hfderiv x,
      LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, L]
    exact Finset.sum_eq_zero fun k _ => by
      by_cases hjk : j = k
      · subst hjk; simp [hij.symm]
      · simp [hjk]
  · exact ((hg.comp (L.contDiff.comp contDiff_fst)).smul contDiff_const).contDiffOn
  · by_cases hkj : j = k
    · subst hkj; simp [EuclideanSpace.single, hg_per]
    · simp [EuclideanSpace.single, hkj]

/-- Sanity check: the zero vector field satisfies `InitialVelocityConditionDecay`. -/
@[category test, AMS 35 76]
theorem initialVelocityConditionDecay_zero :
    InitialVelocityConditionDecay (0 : ℝ^n → ℝ^n) where
  div_free := divergence_zero
  smooth := contDiff_const
  decay _ _ := ⟨0, fun _ => by simp⟩

/-- Sanity check: every constant vector field satisfies `InitialVelocityConditionPeriodic`. -/
@[category test, AMS 35 76]
theorem initialVelocityConditionPeriodic_const (c : ℝ^n) :
    InitialVelocityConditionPeriodic (fun _ : ℝ^n => c) where
  div_free := divergence_const c
  smooth := contDiff_const
  isOnePeriodic _ _ := rfl

/-- Sanity check: the 3D sinusoidal shear flow $u(x, t) = (\sin(2\pi x_1), 0, 0)$ with zero
pressure is a global smooth 1-periodic Euler solution on $\mathbb{R}^3 / \mathbb{Z}^3$. -/
@[category test, AMS 35 76]
theorem shear_flow_sin_3D :
    EulerExistenceAndSmoothnessPeriodic
      (fun x : ℝ³ => Real.sin (2 * Real.pi * x 1) • EuclideanSpace.single (0 : Fin 3) 1)
      (fun x _ => Real.sin (2 * Real.pi * x 1) • EuclideanSpace.single (0 : Fin 3) 1)
      (fun _ _ => 0) :=
  EulerExistenceAndSmoothnessPeriodic.shear_flow_solution (g := fun s => Real.sin (2 * Real.pi * s))
    (by decide) (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    (fun s => by rw [mul_add, mul_one, Real.sin_add_two_pi])

/-- Does every smooth, rapidly-decaying, divergence-free initial velocity field
$u_0 : \mathbb{R}^3 \to \mathbb{R}^3$ admit a global smooth finite-energy solution
$(u, p)$ to the 3D incompressible Euler equations on $\mathbb{R}^3 \times [0, \infty)$?

Answer: no. OpenAI (September 2026) constructed compactly supported, smooth, divergence-free
initial data on $\mathbb{R}^3$ with no global smooth finite-energy solution, with a Lean 4 proof
of `Euler.euler_breakdown_R3` in
[`Euler/Solution.lean`](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/Euler/Solution.lean)
(challenge statement in
[`ComparatorChallenges/Euler.lean`](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/ComparatorChallenges/Euler.lean),
accompanying [the Euler paper](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf)). -/
@[category research solved, question, AMS 35 76]
theorem euler_existence_and_smoothness_R3 :
    ¬ ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
      ∃ u p, EulerExistenceAndSmoothnessRn u₀ u p := by
  sorry

/-- Does every smooth, 1-periodic, divergence-free initial velocity field
$u_0 : \mathbb{R}^3 \to \mathbb{R}^3$ admit a global smooth 1-periodic solution
$(u, p)$ to the 3D incompressible Euler equations on
$(\mathbb{R}^3 / \mathbb{Z}^3) \times [0, \infty)$?

Alpöge, Buckmaster, and Coiculescu (November 2026,
[arXiv:2611.26772](https://arxiv.org/abs/2611.26772)) claim finite-time singularity formation
for unforced smooth periodic 3D Euler initial data; this statement is kept `research open`
pending peer review. -/
@[category research open, question, AMS 35 76]
theorem euler_existence_and_smoothness_periodic :
    ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
      ∃ u p, EulerExistenceAndSmoothnessPeriodic u₀ u p := by
  sorry

/-- Global existence and smoothness for the 2D incompressible Euler equations on $\mathbb{R}^2$.

Unlike the 3D case, vortex stretching is absent in two spatial dimensions and vorticity is
conserved along particle trajectories. Global existence for 2D incompressible Euler flows was
first proved by Wolibner (1933) on bounded domains and Hölder (1933) on $\mathbb{R}^2$; see
Majda and Bertozzi (2002) for the modern $C^\infty$ theory. -/
@[category research solved, AMS 35 76]
theorem euler_existence_and_smoothness_R2 :
    ∀ u₀ : ℝ² → ℝ², InitialVelocityConditionDecay u₀ →
      ∃ u p, EulerExistenceAndSmoothnessRn u₀ u p := by
  sorry

/-- Global existence and smoothness for the 2D incompressible Euler equations on the 2-torus
$\mathbb{R}^2 / \mathbb{Z}^2$.

As on $\mathbb{R}^2$, the absence of vortex stretching ensures global smooth 1-periodic
solutions for all smooth 1-periodic divergence-free initial data (Wolibner 1933, Hölder 1933;
see also Majda and Bertozzi 2002). -/
@[category research solved, AMS 35 76]
theorem euler_existence_and_smoothness_periodic_2D :
    ∀ u₀ : ℝ² → ℝ², InitialVelocityConditionPeriodic u₀ →
      ∃ u p, EulerExistenceAndSmoothnessPeriodic u₀ u p := by
  sorry

end EulerEquations
