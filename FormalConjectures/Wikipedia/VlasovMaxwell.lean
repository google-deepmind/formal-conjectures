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
# Global Regularity of the 3D Relativistic Vlasov–Maxwell System

The three-dimensional relativistic Vlasov–Maxwell (RVM) system models a collisionless plasma
consisting of a single species of relativistic charged particles interacting through their
self-consistent electromagnetic field. In normalized units ($c = e = m = \varepsilon_0 = \mu_0 = 1$),
the phase-space distribution function $f(t, x, v) \ge 0$ and the electric and magnetic fields
$E(t, x), B(t, x) \in \mathbb{R}^3$ on $[0, \infty) \times \mathbb{R}^3 \times \mathbb{R}^3$
satisfy:
- the relativistic Vlasov transport equation
  $$\partial_t f + \hat{v} \cdot \nabla_x f + (E + \hat{v} \times B) \cdot \nabla_v f = 0,$$
  where $\hat{v} = v / \sqrt{1 + |v|^2}$ is the relativistic velocity;
- the charge and current densities
  $$\rho(t, x) = \int_{\mathbb{R}^3} f(t, x, v)\, dv, \qquad
    J(t, x) = \int_{\mathbb{R}^3} \hat{v}\, f(t, x, v)\, dv;$$
- Maxwell's equations
  $$\partial_t E - \nabla \times B = -J, \qquad \partial_t B + \nabla \times E = 0, \qquad
    \nabla \cdot E = \rho, \qquad \nabla \cdot B = 0.$$

A fundamental open problem in mathematical physics and partial differential equations is whether
arbitrary smooth initial data $(f_0, E_0, B_0)$—with $f_0 \ge 0$ compactly supported, $E_0, B_0$
smooth of finite electromagnetic energy ($L^2$) vanishing at infinity, and satisfying the Gauss
compatibility constraints $\nabla \cdot E_0 = \int_{\mathbb{R}^3} f_0(\cdot, v)\, dv$ and
$\nabla \cdot B_0 = 0$—launch a global-in-time smooth ($C^\infty$) classical solution on
$[0, \infty)$. Note that for a single species with $f_0 \ge 0$ and $f_0 \not\equiv 0$, the
divergence theorem precludes $E_0$ from being compactly supported because Gauss's law produces an
$O(|x|^{-2})$ Coulomb tail at spatial infinity, which nonetheless belongs to $L^2(\mathbb{R}^3)$
and vanishes as $|x| \to \infty$. Glassey and Strauss [GS86] established that a smooth solution can
be continued globally as long as the momentum support of $f$ remains bounded on finite time
intervals; later continuation criteria were proved by Luk and Strain [LS14] and others, yet
unconditional global regularity for large data remains open.

*References:*
- [Wikipedia: Vlasov equation](https://en.wikipedia.org/wiki/Vlasov_equation)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- [GS86] Glassey, R. T. and Strauss, W. A., *Singularity formation in a collisionless plasma
  could occur only at high velocities*. Arch. Rational Mech. Anal. 92 (1986), 59–90.
- [LS14] Luk, J. and Strain, R. M., *A new continuation criterion for the relativistic
  Vlasov–Maxwell system*. Comm. Math. Phys. 331 (2014), 1005–1027.
-/

@[expose] public section

open ContDiff Set MeasureTheory EuclideanGeometry

namespace VlasovMaxwell

/-- The cross product $u \times v$ of two vectors in $\mathbb{R}^3$. -/
def cross (u v : ℝ³) : ℝ³ :=
  WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)

/-- The relativistic velocity $\hat{v} = v / \sqrt{1 + |v|^2}$ associated with momentum
$v \in \mathbb{R}^3$ (in normalized units with $c = m = 1$). -/
noncomputable def relativisticVelocity (v : ℝ³) : ℝ³ :=
  (√(1 + ‖v‖ ^ 2))⁻¹ • v

/-- The divergence $\nabla \cdot F$ of a vector field $F : \mathbb{R}^3 \to \mathbb{R}^3$,
computed as the trace of the Fréchet derivative. -/
noncomputable def divergence (F : ℝ³ → ℝ³) (x : ℝ³) : ℝ :=
  (fderiv ℝ F x).trace ℝ ℝ³

/-- The curl $\nabla \times F$ of a vector field $F : \mathbb{R}^3 \to \mathbb{R}^3$ at $x$:
$$(\nabla \times F)(x) = (\partial_1 F_2 - \partial_2 F_1,\;
  \partial_2 F_0 - \partial_0 F_2,\;
  \partial_0 F_1 - \partial_1 F_0)(x).$$ -/
noncomputable def curl (F : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  let D := fderiv ℝ F x
  let d (i j : Fin 3) : ℝ := (D (EuclideanSpace.single i 1)) j
  WithLp.toLp 2 ![d 1 2 - d 2 1, d 2 0 - d 0 2, d 0 1 - d 1 0]

/-- The charge density $\rho(t, x) = \int_{\mathbb{R}^3} f(t, x, v)\, dv$. -/
noncomputable def chargeDensity (f : ℝ → ℝ³ → ℝ³ → ℝ) (t : ℝ) (x : ℝ³) : ℝ :=
  ∫ v : ℝ³, f t x v

/-- The current density $J(t, x) = \int_{\mathbb{R}^3} \hat{v}\, f(t, x, v)\, dv$. -/
noncomputable def currentDensity (f : ℝ → ℝ³ → ℝ³ → ℝ) (t : ℝ) (x : ℝ³) : ℝ³ :=
  ∫ v : ℝ³, f t x v • relativisticVelocity v

/-- Smooth initial data $(f_0, E_0, B_0)$ for the 3D relativistic Vlasov–Maxwell system:
$f_0 \in C_c^\infty(\mathbb{R}^3 \times \mathbb{R}^3)$ is non-negative and compactly supported,
while $E_0, B_0 \in C^\infty(\mathbb{R}^3, \mathbb{R}^3)$ have finite electromagnetic energy
($L^2$), vanish at spatial infinity, and satisfy the Gauss compatibility constraints. -/
structure InitialData (f₀ : ℝ³ → ℝ³ → ℝ) (E₀ B₀ : ℝ³ → ℝ³) : Prop where
  /-- The initial distribution function $f_0$ is smooth on $\mathbb{R}^3 \times \mathbb{R}^3$. -/
  f₀_smooth : ContDiff ℝ ∞ (Function.uncurry f₀)
  /-- The initial distribution function $f_0$ has compact support. -/
  f₀_compactSupport : HasCompactSupport (Function.uncurry f₀)
  /-- The initial distribution function $f_0$ is non-negative. -/
  f₀_nonneg : ∀ x v, 0 ≤ f₀ x v
  /-- The initial electric field $E_0$ is smooth. -/
  E₀_smooth : ContDiff ℝ ∞ E₀
  /-- The initial electric field $E_0$ has finite $L^2$ energy. -/
  E₀_finite_energy : Integrable (fun x => ‖E₀ x‖ ^ 2)
  /-- The initial electric field $E_0$ vanishes at spatial infinity. -/
  E₀_tendsto_zero : Filter.Tendsto E₀ (Filter.cocompact ℝ³) (nhds 0)
  /-- The initial magnetic field $B_0$ is smooth. -/
  B₀_smooth : ContDiff ℝ ∞ B₀
  /-- The initial magnetic field $B_0$ has finite $L^2$ energy. -/
  B₀_finite_energy : Integrable (fun x => ‖B₀ x‖ ^ 2)
  /-- The initial magnetic field $B_0$ vanishes at spatial infinity. -/
  B₀_tendsto_zero : Filter.Tendsto B₀ (Filter.cocompact ℝ³) (nhds 0)
  /-- Gauss's law for electricity at $t = 0$:
  $\nabla \cdot E_0(x) = \int_{\mathbb{R}^3} f_0(x, v)\, dv$. -/
  gauss_E : ∀ x, divergence E₀ x = ∫ v : ℝ³, f₀ x v
  /-- Gauss's law for magnetism at $t = 0$: $\nabla \cdot B_0(x) = 0$. -/
  gauss_B : ∀ x, divergence B₀ x = 0

/-- A global smooth ($C^\infty$) classical solution $(f, E, B)$ to the 3D relativistic
Vlasov–Maxwell system on $[0, \infty)$ with initial data $(f_0, E_0, B_0)$. -/
structure IsGlobalSmoothSolution
    (f₀ : ℝ³ → ℝ³ → ℝ) (E₀ B₀ : ℝ³ → ℝ³)
    (f : ℝ → ℝ³ → ℝ³ → ℝ) (E B : ℝ → ℝ³ → ℝ³) : Prop where
  /-- $f$ is smooth on $[0, \infty) \times \mathbb{R}^3 \times \mathbb{R}^3$. -/
  f_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ³ × ℝ³ => f p.1 p.2.1 p.2.2) (Set.Ici 0 ×ˢ Set.univ)
  /-- $E$ is smooth on $[0, \infty) \times \mathbb{R}^3$. -/
  E_smooth : ContDiffOn ℝ ∞ (Function.uncurry E) (Set.Ici 0 ×ˢ Set.univ)
  /-- $B$ is smooth on $[0, \infty) \times \mathbb{R}^3$. -/
  B_smooth : ContDiffOn ℝ ∞ (Function.uncurry B) (Set.Ici 0 ×ˢ Set.univ)
  /-- The distribution function remains non-negative for all $t \ge 0$. -/
  f_nonneg : ∀ t ≥ 0, ∀ x v, 0 ≤ f t x v
  /-- For each $t \ge 0$ and $x \in \mathbb{R}^3$, $v \mapsto f(t, x, v)$ is integrable, so
  $\rho(t, x)$ and $J(t, x)$ are well-defined Lebesgue integrals. -/
  f_integrable : ∀ t ≥ 0, ∀ x, Integrable (f t x ·)
  /-- Relativistic Vlasov equation:
  $\partial_t f + \hat{v} \cdot \nabla_x f + (E + \hat{v} \times B) \cdot \nabla_v f = 0$. -/
  vlasov : ∀ t ≥ 0, ∀ x v,
    derivWithin (f · x v) (Set.Ici 0) t +
      fderiv ℝ (f t · v) x (relativisticVelocity v) +
      fderiv ℝ (f t x ·) v (E t x + cross (relativisticVelocity v) (B t x)) = 0
  /-- Ampère–Maxwell equation: $\partial_t E - \nabla \times B = -J$. -/
  ampere_maxwell : ∀ t ≥ 0, ∀ x,
    derivWithin (E · x) (Set.Ici 0) t - curl (B t) x = -currentDensity f t x
  /-- Faraday's law: $\partial_t B + \nabla \times E = 0$. -/
  faraday : ∀ t ≥ 0, ∀ x,
    derivWithin (B · x) (Set.Ici 0) t + curl (E t) x = 0
  /-- Gauss's law for electricity: $\nabla \cdot E = \rho$. -/
  gauss_E : ∀ t ≥ 0, ∀ x, divergence (E t) x = chargeDensity f t x
  /-- Gauss's law for magnetism: $\nabla \cdot B = 0$. -/
  gauss_B : ∀ t ≥ 0, ∀ x, divergence (B t) x = 0
  /-- Initial condition for $f$: $f(0, x, v) = f_0(x, v)$. -/
  initial_f : ∀ x v, f 0 x v = f₀ x v
  /-- Initial condition for $E$: $E(0, x) = E_0(x)$. -/
  initial_E : ∀ x, E 0 x = E₀ x
  /-- Initial condition for $B$: $B(0, x) = B_0(x)$. -/
  initial_B : ∀ x, B 0 x = B₀ x

/-- The vacuum fields $(0, 0, 0)$ satisfy the initial data conditions for the 3D relativistic
Vlasov–Maxwell system. -/
@[category test, AMS 35]
theorem initialData_vacuum :
    InitialData (fun _ _ => 0) (fun _ => 0) (fun _ => 0) where
  f₀_smooth := contDiff_const
  f₀_compactSupport := HasCompactSupport.zero
  f₀_nonneg _ _ := le_rfl
  E₀_smooth := contDiff_const
  E₀_finite_energy := by simp
  E₀_tendsto_zero := tendsto_const_nhds
  B₀_smooth := contDiff_const
  B₀_finite_energy := by simp
  B₀_tendsto_zero := tendsto_const_nhds
  gauss_E x := by simp [divergence]
  gauss_B x := by simp [divergence]

/-- The vacuum solution $(f, E, B) = (0, 0, 0)$ is a global smooth classical solution to the
3D relativistic Vlasov–Maxwell system. -/
@[category test, AMS 35]
theorem isGlobalSmoothSolution_vacuum :
    IsGlobalSmoothSolution (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) where
  f_smooth := contDiff_const.contDiffOn
  E_smooth := contDiff_const.contDiffOn
  B_smooth := contDiff_const.contDiffOn
  f_nonneg _ _ _ _ := le_rfl
  f_integrable _ _ _ := integrable_zero _ _ _
  vlasov _ _ _ _ := by simp
  ampere_maxwell _ _ _ := by
    ext i
    fin_cases i <;> simp [curl, currentDensity]
  faraday _ _ _ := by
    ext i
    fin_cases i <;> simp [curl]
  gauss_E _ _ _ := by simp [divergence, chargeDensity]
  gauss_B _ _ _ := by simp [divergence]
  initial_f _ _ := rfl
  initial_E _ := rfl
  initial_B _ := rfl

/--
Does every smooth initial datum $(f_0, E_0, B_0)$—with $f_0 \in C_c^\infty(\mathbb{R}^3 \times
\mathbb{R}^3)$ non-negative, $E_0, B_0 \in C^\infty(\mathbb{R}^3, \mathbb{R}^3)$ of finite $L^2$
energy vanishing at infinity, and satisfying the Gauss compatibility constraints
$\nabla \cdot E_0 = \int_{\mathbb{R}^3} f_0\, dv$ and $\nabla \cdot B_0 = 0$—admit a
global-in-time smooth ($C^\infty$) classical solution $(f, E, B)$ to the 3D relativistic
Vlasov–Maxwell system on $[0, \infty)$?
-/
@[category research open, question, AMS 35]
theorem vlasov_maxwell_global_regularity :
    ∀ (f₀ : ℝ³ → ℝ³ → ℝ) (E₀ B₀ : ℝ³ → ℝ³),
      InitialData f₀ E₀ B₀ →
      ∃ (f : ℝ → ℝ³ → ℝ³ → ℝ) (E B : ℝ → ℝ³ → ℝ³),
        IsGlobalSmoothSolution f₀ E₀ B₀ f E B := by
  sorry

end VlasovMaxwell
