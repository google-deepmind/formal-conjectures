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
# The Birkhoff–Poritsky billiard conjecture

Let $\Omega \subset \mathbb{R}^2$ be a bounded strictly convex domain with smooth boundary. The
billiard map sends an oriented chord to the next chord by the optical reflection law. The map is
integrable near the boundary when a collar neighborhood of the boundary in phase space is foliated
by rotational invariant curves (equivalently, caustics near $\partial \Omega$).

The Birkhoff–Poritsky conjecture asserts that if the billiard map is integrable near the boundary,
then $\partial \Omega$ is an ellipse.

The algebraic form of the conjecture, with polynomial integrals, is known. The conjecture is also
known for centrally symmetric tables under a total integrability hypothesis, and locally near
ellipses. The global conjecture for arbitrary smooth strictly convex planar domains remains open.

*References:*
- [Bi27] G. D. Birkhoff, *Dynamical Systems*, AMS Colloquium Publications **9**, 1927.
- [Po50] H. Poritsky, *The billiard ball problem on a table with a convex boundary — an
  illustrative dynamical problem*, Ann. of Math. **51** (1950), 446–470.
- [KS18] V. Kaloshin and A. Sorrentino, *On the local Birkhoff conjecture for convex billiards*,
  Ann. of Math. **188** (2018), 315–380.
- [BM22] M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric
  billiard tables*, Ann. of Math. **196** (2022), 389–413.
- [BM25] M. Bialy and A. E. Mironov, *Integrable Billiards and Related Topics*, 2025.
  arXiv:2510.03790.
- [Ko26] I. Koval, *Local strong Birkhoff conjecture and local spectral uniqueness of almost every
  ellipse*, Invent. Math. **244** (2026), 221–298.
-/

@[expose] public section

open scoped ContDiff

namespace BirkhoffBilliardConjecture

/-- A subset of the plane is an ellipse when it is the level set $Q(p - c) = 1$ of a positive
definite quadratic form. -/
def IsEllipse (S : Set (ℝ × ℝ)) : Prop :=
  ∃ (c : ℝ × ℝ) (A B C : ℝ),
    0 < A ∧ 0 < C ∧ 0 < A * C - B ^ 2 ∧
      S = {p | A * (p.1 - c.1) ^ 2 + 2 * B * (p.1 - c.1) * (p.2 - c.2) +
        C * (p.2 - c.2) ^ 2 = 1}

/-- A bounded strictly convex planar billiard table with smooth, arc-length parametrized,
positively oriented boundary $\partial \Omega$. -/
structure SmoothStrictlyConvexTable where
  /-- The planar billiard domain $\Omega \subset \mathbb{R}^2$. -/
  domain : Set (ℝ × ℝ)
  /-- The interior of the billiard domain is nonempty. -/
  interior_nonempty : (interior domain).Nonempty
  /-- The domain is convex. -/
  convex : Convex ℝ domain
  /-- The domain is strictly convex. -/
  strictConvex : StrictConvex ℝ domain
  /-- The domain is bounded. -/
  bounded : Bornology.IsBounded domain
  /-- The perimeter $L > 0$ of the boundary curve. -/
  period : ℝ
  /-- The perimeter is positive. -/
  period_pos : 0 < period
  /-- A smooth, positively oriented, unit-speed parametrization $\gamma : \mathbb{R} \to \mathbb{R}^2$
  of $\partial \Omega$. -/
  curve : ℝ → ℝ × ℝ
  /-- The boundary curve is $C^\infty$. -/
  curve_smooth : ContDiff ℝ ∞ curve
  /-- The parametrization is $L$-periodic. -/
  curve_periodic : ∀ s, curve (s + period) = curve s
  /-- The parametrization has unit speed $|\gamma'(s)| = 1$. -/
  curve_unit_speed : ∀ s,
    (deriv (fun t => (curve t).1) s) ^ 2 + (deriv (fun t => (curve t).2) s) ^ 2 = 1
  /-- The parametrization is injective on one period $[0, L)$. -/
  curve_injOn : Set.InjOn curve (Set.Ico 0 period)
  /-- The range of $\gamma$ is the topological boundary $\partial \Omega$. -/
  boundary_eq_frontier : Set.range curve = frontier domain
  /-- The signed curvature is everywhere strictly positive (strict convexity and counterclockwise
  orientation). -/
  curvature_pos : ∀ s,
    0 < deriv (fun t => (curve t).1) s *
          deriv (fun t => deriv (fun u => (curve u).2) t) s -
        deriv (fun t => (curve t).2) s *
          deriv (fun t => deriv (fun u => (curve u).1) t) s

/-- The unit tangent vector $T(s) = \gamma'(s)$ at boundary parameter $s$. -/
noncomputable def SmoothStrictlyConvexTable.tangent (T : SmoothStrictlyConvexTable) (s : ℝ) :
    ℝ × ℝ :=
  (deriv (fun t => (T.curve t).1) s, deriv (fun t => (T.curve t).2) s)

/-- The inward-pointing unit normal vector $N(s) = (-T_y(s), T_x(s))$ at boundary parameter $s$. -/
noncomputable def SmoothStrictlyConvexTable.inwardNormal (T : SmoothStrictlyConvexTable) (s : ℝ) :
    ℝ × ℝ :=
  (-(T.tangent s).2, (T.tangent s).1)

/-- The outgoing unit ray direction at boundary parameter $s$ with reflection angle $\theta$
measured from the positive tangent $T(s)$ toward the inward normal $N(s)$. -/
noncomputable def SmoothStrictlyConvexTable.rayDir (T : SmoothStrictlyConvexTable) (s θ : ℝ) :
    ℝ × ℝ :=
  (Real.cos θ * (T.tangent s).1 + Real.sin θ * (T.inwardNormal s).1,
   Real.cos θ * (T.tangent s).2 + Real.sin θ * (T.inwardNormal s).2)

/-- The geometric billiard reflection relation: an outgoing ray from $\gamma(s)$ at angle
$\theta \in (0, \pi)$ hits $\partial \Omega$ again at $\gamma(s')$ and reflects with outgoing
angle $\theta' \in (0, \pi)$ according to the optical law of reflection. -/
def SmoothStrictlyConvexTable.IsBilliardStep (T : SmoothStrictlyConvexTable)
    (s θ s' θ' : ℝ) : Prop :=
  0 < θ ∧ θ < Real.pi ∧ 0 < θ' ∧ θ' < Real.pi ∧
  (∃ ℓ : ℝ, 0 < ℓ ∧
    (T.curve s').1 = (T.curve s).1 + ℓ * (T.rayDir s θ).1 ∧
    (T.curve s').2 = (T.curve s).2 + ℓ * (T.rayDir s θ).2) ∧
  (T.rayDir s θ).1 * (T.tangent s').1 + (T.rayDir s θ).2 * (T.tangent s').2 = Real.cos θ' ∧
  (T.rayDir s θ).1 * (T.inwardNormal s').1 + (T.rayDir s θ).2 * (T.inwardNormal s').2 =
    -Real.sin θ'

/-- A continuous $L$-periodic graph $\theta = \varphi(s)$ in the phase cylinder
$(\mathbb{R}/L\mathbb{Z}) \times (0, \pi)$ that is invariant under the billiard dynamics. -/
def IsRotationalInvariantCurve (T : SmoothStrictlyConvexTable) (φ : ℝ → ℝ) : Prop :=
  Continuous φ ∧
  (∀ s, φ (s + T.period) = φ s) ∧
  (∀ s, 0 < φ s ∧ φ s < Real.pi) ∧
  (∀ s s' θ', T.IsBilliardStep s (φ s) s' θ' → θ' = φ s')

/-- The billiard table is Birkhoff-integrable near the boundary if a collar neighborhood
$(\mathbb{R}/L\mathbb{Z}) \times (0, \varepsilon)$ of the boundary in phase space is foliated by
rotational invariant curves (see [KS18, pp. 316–319] and [BM25, §1]). -/
def IsBirkhoffIntegrable (T : SmoothStrictlyConvexTable) : Prop :=
  ∃ (ε : ℝ) (ℱ : Set (ℝ → ℝ)), 0 < ε ∧ ε < Real.pi ∧
    (∀ φ ∈ ℱ, IsRotationalInvariantCurve T φ) ∧
    (∀ φ₁ ∈ ℱ, ∀ φ₂ ∈ ℱ, (∃ s, φ₁ s = φ₂ s) → φ₁ = φ₂) ∧
    ∀ s₀ θ₀, 0 < θ₀ → θ₀ < ε → ∃ φ ∈ ℱ, φ s₀ = θ₀

/-- The unit circle is an ellipse. -/
@[category test, AMS 37 52]
theorem unit_circle_isEllipse : IsEllipse {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
  refine ⟨(0, 0), 1, 0, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  ext p
  simp

/-- The standard ellipse $x^2 / a^2 + y^2 / b^2 = 1$ with $a, b > 0$ satisfies `IsEllipse`. -/
@[category test, AMS 37 52]
theorem standard_ellipse_isEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsEllipse {p : ℝ × ℝ | p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 = 1} := by
  refine ⟨(0, 0), 1 / a ^ 2, 0, 1 / b ^ 2, by positivity, by positivity, by simp; positivity, ?_⟩
  ext p
  simp [div_eq_mul_inv, mul_comm]

/-- A translated ellipse is still an ellipse. -/
@[category test, AMS 37 52]
theorem isEllipse_translate {S : Set (ℝ × ℝ)} (hS : IsEllipse S) (v : ℝ × ℝ) :
    IsEllipse ((fun p => (p.1 + v.1, p.2 + v.2)) '' S) := by
  rcases hS with ⟨c, A, B, C, hA, hC, hdet, rfl⟩
  refine ⟨(c.1 + v.1, c.2 + v.2), A, B, C, hA, hC, hdet, ?_⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h1 : q.1 + v.1 - (c.1 + v.1) = q.1 - c.1 := by ring
    have h2 : q.2 + v.2 - (c.2 + v.2) = q.2 - c.2 := by ring
    simpa [h1, h2] using hq
  · intro hp
    refine ⟨(p.1 - v.1, p.2 - v.2), ?_, by ext <;> simp⟩
    have h1 : p.1 - v.1 - c.1 = p.1 - (c.1 + v.1) := by ring
    have h2 : p.2 - v.2 - c.2 = p.2 - (c.2 + v.2) := by ring
    simpa [h1, h2] using hp

/-- For the unit circle $\gamma(s) = (\cos s, \sin s)$, the billiard chord from $s$ at angle
$\theta \in (0, \pi)$ hits at $s + 2\theta$ with preserved angle $\theta$. -/
@[category test, AMS 37 52]
theorem unit_circle_billiard_step_formula (s θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    let curve : ℝ → ℝ × ℝ := fun t => (Real.cos t, Real.sin t)
    let tang : ℝ → ℝ × ℝ := fun t => (-Real.sin t, Real.cos t)
    let norm : ℝ → ℝ × ℝ := fun t => (-Real.cos t, -Real.sin t)
    let dir : ℝ × ℝ :=
      (Real.cos θ * (tang s).1 + Real.sin θ * (norm s).1,
       Real.cos θ * (tang s).2 + Real.sin θ * (norm s).2)
    0 < 2 * Real.sin θ ∧
    (curve (s + 2 * θ)).1 = (curve s).1 + (2 * Real.sin θ) * dir.1 ∧
    (curve (s + 2 * θ)).2 = (curve s).2 + (2 * Real.sin θ) * dir.2 ∧
    dir.1 * (tang (s + 2 * θ)).1 + dir.2 * (tang (s + 2 * θ)).2 = Real.cos θ ∧
    dir.1 * (norm (s + 2 * θ)).1 + dir.2 * (norm (s + 2 * θ)).2 = -Real.sin θ := by
  dsimp only
  refine ⟨by nlinarith [Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ], ?_, ?_, ?_, ?_⟩
  · rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination 2 * Real.cos s * Real.sin_sq_add_cos_sq θ
  · rw [Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination 2 * Real.sin s * Real.sin_sq_add_cos_sq θ
  · rw [Real.sin_add, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination
      (2 * Real.cos θ ^ 3 - Real.cos θ + 2 * Real.sin θ ^ 2 * Real.cos θ) *
        Real.sin_sq_add_cos_sq s +
      (2 * Real.cos θ) * Real.sin_sq_add_cos_sq θ
  · rw [Real.sin_add, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination
      (-2 * Real.sin θ * Real.cos θ ^ 2 + Real.sin θ - 2 * Real.sin θ ^ 3) *
        Real.sin_sq_add_cos_sq s +
      (2 * Real.sin θ * Real.sin s ^ 2 + 2 * Real.sin θ * Real.cos s ^ 2 - 2 * Real.sin θ) *
        Real.sin_sq_add_cos_sq θ

/--
**The Birkhoff–Poritsky billiard conjecture.** If a bounded strictly convex planar billiard table
with smooth boundary is Birkhoff-integrable near the boundary, then its boundary is an ellipse.
-/
@[category research open, AMS 37 52]
theorem birkhoff_billiard_conjecture (T : SmoothStrictlyConvexTable)
    (hInt : IsBirkhoffIntegrable T) :
    IsEllipse (Set.range T.curve) := by
  sorry

end BirkhoffBilliardConjecture
