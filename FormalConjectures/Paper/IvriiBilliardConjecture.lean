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
# Ivrii's billiard conjecture in dimension $d \ge 3$

Ivrii proved the two-term Weyl law for the Dirichlet and Neumann Laplacians on a smooth bounded
domain under the assumption that periodic billiard trajectories have Liouville measure zero, and
conjectured that this vanishing always holds.

The conjecture for $d = 2$ is the subject of a December 2026 preprint. The case $d \ge 3$ remains
open. The cases of $3$-periodic and $4$-periodic orbits were treated by Rychlik and Vorobets.

*References:*
- [Ivr80] V. Ya. Ivrii, *Second term of the spectral asymptotic expansion of the Laplace--Beltrami
  operator on manifolds with boundary*, Funct. Anal. Appl. **14** (1980), 98–106.
- [Ryc89] M. Rychlik, *Periodic points of the billiard ball map in a convex domain*,
  J. Differential Geom. **30** (1989), 191–205.
- [Vor94] Ya. B. Vorobets, *On the measure of the set of periodic points of a billiard*,
  Math. Notes **55** (1994), 455–460.
- [HHZ26] H. Hu, L.-H. Huang and W. Zou, *Ivrii's conjecture and the two-term Weyl law in the
  plane*, arXiv:2612.30032, 2026.

*AMS classification:* 37D50, 58J50.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace IvriiBilliardConjecture

/-- A bounded open set with smooth boundary, presented as a regular sublevel set. -/
structure SmoothBoundedDomain (d : ℕ) where
  /-- The underlying open set. -/
  carrier : Set (EuclideanSpace ℝ (Fin d))
  /-- A smooth defining function. -/
  defining : EuclideanSpace ℝ (Fin d) → ℝ
  isOpen_carrier : IsOpen carrier
  isBounded_carrier : Bornology.IsBounded carrier
  nonempty_carrier : carrier.Nonempty
  contDiff_defining : ContDiff ℝ ⊤ defining
  carrier_eq : carrier = {x | defining x < 0}
  regular_boundary :
    ∀ x ∈ frontier carrier, defining x = 0 ∧ fderiv ℝ defining x ≠ 0

/-- Specular reflection of `v` across the hyperplane orthogonal to `n`. -/
noncomputable def reflectAcross {d : ℕ} (n v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  v - (2 * ⟪v, n⟫) • n

/-- The outward unit normal of a smooth domain at a boundary point. -/
noncomputable def unitNormal {d : ℕ} (Ω : SmoothBoundedDomain d)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (‖gradient Ω.defining x‖)⁻¹ • gradient Ω.defining x

/-- A periodic billiard orbit of period at least $2$ through the phase point `(x₀, v₀)`. -/
def IsPeriodicBilliardOrbit {d : ℕ} (Ω : SmoothBoundedDomain d)
    (x0 v0 : EuclideanSpace ℝ (Fin d)) : Prop :=
  v0 ≠ 0 ∧
    ∃ m : ℕ,
      ∃ (p u : Fin (m + 2) → EuclideanSpace ℝ (Fin d)) (t : Fin (m + 2) → ℝ),
        (∀ i, p i ∈ frontier Ω.carrier ∧ ‖u i‖ = 1 ∧ 0 < t i) ∧
          (∀ i, p (i + 1) = p i + t i • u i) ∧
            (∀ i, ∀ s ∈ Ioo (0 : ℝ) (t i), p i + s • u i ∈ Ω.carrier) ∧
              (∀ i, 0 < ⟪u i, unitNormal Ω (p (i + 1))⟫) ∧
                (∀ i, u (i + 1) = reflectAcross (unitNormal Ω (p (i + 1))) (u i)) ∧
                  ∃ i, ∃ s ∈ Ioo (0 : ℝ) (t i),
                    x0 = p i + s • u i ∧ (‖v0‖)⁻¹ • v0 = u i

/-- Initial conditions in `Ω × (B(0,1) \ {0})` that lie on a periodic billiard orbit. -/
def periodicBilliardSet {d : ℕ} (Ω : SmoothBoundedDomain d) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {q | q.1 ∈ Ω.carrier ∧ q.2 ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ {0} ∧
    IsPeriodicBilliardOrbit Ω q.1 q.2}

/-- Reflection across a unit normal is an involution. -/
@[category test, AMS 37 58]
theorem reflectAcross_involutive {d : ℕ} {n v : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    reflectAcross n (reflectAcross n v) = v := by
  have hnn : ⟪n, n⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  simp only [reflectAcross, inner_sub_left, real_inner_smul_left, hnn]
  module

/-- Reflection across a unit normal preserves the Euclidean norm. -/
@[category test, AMS 37 58]
theorem reflectAcross_norm {d : ℕ} {n v : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    ‖reflectAcross n v‖ = ‖v‖ := by
  have hnn : ⟪n, n⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  have hsq : ‖reflectAcross n v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [reflectAcross, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm n v, hnn]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Reflection across a unit normal reverses the normal component. -/
@[category test, AMS 37 58]
theorem reflectAcross_inner {d : ℕ} {n v : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    ⟪reflectAcross n v, n⟫ = -⟪v, n⟫ := by
  have hnn : ⟪n, n⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  simp [reflectAcross, inner_sub_left, real_inner_smul_left, hn]
  ring

/-- The open unit ball is a smooth bounded domain, with defining function $\|x\|^2 - 1$. -/
@[category test, AMS 37 58]
theorem unitBall_isSmoothBoundedDomain {d : ℕ} (hd : 1 ≤ d) :
    ∃ Ω : SmoothBoundedDomain d,
      Ω.carrier = ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
        Ω.defining = fun x => ‖x‖ ^ 2 - 1 := by
  have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.1 hd
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hd0)
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ‖x‖ ^ 2 - 1
  refine ⟨{
    carrier := ball (0 : EuclideanSpace ℝ (Fin d)) 1
    defining := φ
    isOpen_carrier := isOpen_ball
    isBounded_carrier := isBounded_ball
    nonempty_carrier := ⟨0, mem_ball_self zero_lt_one⟩
    contDiff_defining := (contDiff_norm_sq ℝ).sub contDiff_const
    carrier_eq := ?_
    regular_boundary := ?_
  }, rfl, rfl⟩
  · ext x
    simp only [mem_ball, dist_zero_right, mem_ofPred_eq, φ]
    constructor
    · intro hx
      nlinarith [norm_nonneg x]
    · intro hx
      nlinarith [norm_nonneg x]
  · intro x hx
    have hxfront : x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rwa [frontier_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero] at hx
    have hxnorm : ‖x‖ = 1 := by
      simpa [mem_sphere, dist_zero_right] using hxfront
    constructor
    · change ‖x‖ ^ 2 - 1 = 0
      simp [hxnorm]
    · have hf : fderiv ℝ φ x = 2 • innerSL ℝ x := by
        have hφ : φ = fun y => ‖y‖ ^ 2 - 1 := rfl
        rw [hφ, fderiv_sub_const, fderiv_norm_sq_apply]
      intro hzero
      have happ : fderiv ℝ φ x x = 0 := by simp [hzero]
      rw [hf] at happ
      simp [innerSL_apply_apply, hxnorm] at happ

/--
Ivrii's billiard conjecture in dimension $d \ge 3$. For every smooth bounded domain
$\Omega \subset \mathbb{R}^d$ with $d \ge 3$, the set of phase points lying on a periodic billiard
orbit has Lebesgue measure zero.
-/
@[category research open, AMS 37 58]
theorem ivrii_billiard_conjecture :
    ∀ d : ℕ, 3 ≤ d → ∀ Ω : SmoothBoundedDomain d,
      (volume.prod volume) (periodicBilliardSet Ω) = 0 := by
  sorry

end IvriiBilliardConjecture
