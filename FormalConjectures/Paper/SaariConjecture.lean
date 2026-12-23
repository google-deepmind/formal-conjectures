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
# Saari's Conjecture

In the Newtonian $n$-body problem in $\mathbb{R}^3$, $n$ point masses $m_1, \dots, m_n > 0$ move
along collision-free classical trajectories $q : \mathbb{R} \to (\mathbb{R}^3)^n$ satisfying
Newton's equations of motion (with $G = 1$):
$$\ddot{q}_i(t) = \sum_{j \ne i} \frac{m_j}{\|q_j(t) - q_i(t)\|^3} (q_j(t) - q_i(t)).$$
The **moment of inertia** about the center of mass $c(t) = \frac{1}{M} \sum_{i=1}^n m_i q_i(t)$
(where $M = \sum_{i=1}^n m_i$) is
$$I(t) = \sum_{i=1}^n m_i \|q_i(t) - c(t)\|^2 = \frac{1}{2M} \sum_{i, j} m_i m_j \|q_i(t) - q_j(t)\|^2.$$

**Saari's Conjecture** [Saa70, Saa05] asserts that every collision-free solution of the Newtonian
$n$-body problem whose moment of inertia $I(t)$ is constant in time must be a **relative
equilibrium** (a rigid motion, i.e., all pairwise distances $\|q_i(t) - q_j(t)\|$ remain
constant in time).

## Known results
- The cases $n = 1$ and $n = 2$ are elementary (verified below).
- The planar equal-mass three-body case was proved by McCord [McC04].
- The collinear $n$-body case was proved by Diacu, Pérez-Chavela, and Santoprete [DPS05].
- The planar three-body case with arbitrary positive masses was proved by Moeckel [Moe05]
  (computer-assisted; see also [Rob06]), and the general three-body case in any Euclidean
  dimension was proved by Moeckel [Moe08].
- The general conjecture for $n \ge 4$ with arbitrary positive masses in $\mathbb{R}^3$ remains
  open.

*References:*
- [Saa70] D. G. Saari, *On bounded solutions of the $n$-body problem*, in Periodic Orbits,
  Stability and Resonances (G. E. O. Giacaglia, ed.), D. Reidel, Dordrecht (1970), 76–81.
- [Saa05] D. G. Saari, *Collisions, Rings, and Other Newtonian $N$-Body Problems* /
  [Saari's conjecture revisited](https://webapps.math.uci.edu/~dsaari/conjecture-revisited.pdf),
  §§1–2.
- [McC04] C. McCord, *Saari's conjecture for the planar three-body problem with equal masses*,
  Celestial Mech. Dynam. Astronom. 89 (2004), 99–118.
- [DPS05] F. Diacu, E. Pérez-Chavela, and M. Santoprete, *Saari's conjecture for the collinear
  $n$-body problem*, Trans. Amer. Math. Soc. 357 (2005), 4215–4223,
  [arXiv:0909.4909](https://arxiv.org/abs/0909.4909).
- [Moe05] R. Moeckel, *A computer assisted proof of Saari's conjecture for the planar
  three-body problem*, Trans. Amer. Math. Soc. 357 (2005), 3105–3117.
- [Moe08] R. Moeckel, *A proof of Saari's conjecture for the three-body problem in $\mathbb{R}^d$*,
  Discrete Contin. Dyn. Syst. Ser. S 1 (2008), no. 4, 631–646,
  [doi:10.3934/dcdss.2008.1.631](https://doi.org/10.3934/dcdss.2008.1.631).
- [Rob06] G. E. Roberts, *Some counterexamples to generalized Saari's conjecture*,
  Trans. Amer. Math. Soc. 358 (2006), 251–265.
-/

@[expose] public section

open scoped BigOperators RealInnerProductSpace
open NewtonianGravity

namespace SaariConjecture

/-- Moment of inertia about the center of mass:
$I(t) = \sum_{i} m_i \|q_i(t) - c(t)\|^2$, where $c(t)$ is `Finset.univ.centerMass m (q t)`. -/
noncomputable def momentOfInertia {n : ℕ} (m : Fin n → ℝ)
    (q : ℝ → Configuration (Fin n)) (t : ℝ) : ℝ :=
  ∑ i : Fin n, m i * ‖q t i - Finset.univ.centerMass m (q t)‖ ^ 2

/-- A configuration trajectory is a *rigid motion* if all pairwise distances are constant in time. -/
def IsRigidMotion {n : ℕ} (q : ℝ → Configuration (Fin n)) : Prop :=
  ∀ i j : Fin n, ∀ t : ℝ, ‖q t i - q t j‖ = ‖q 0 i - q 0 j‖

/--
**Saari's Conjecture** [Saa70, Saa05]:
Every collision-free global classical solution of the Newtonian $n$-body problem in $\mathbb{R}^3$
with positive masses whose moment of inertia $I(t)$ is constant in time must be a rigid motion
(relative equilibrium), meaning all mutual distances $\|q_i(t) - q_j(t)\|$ are constant in time.
-/
@[category research open, AMS 37 70]
theorem saari_conjecture {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q v : ℝ → Configuration (Fin n)} (hsol : IsGlobalSolution m q v)
    (hconst : ∀ t : ℝ, momentOfInertia m q t = momentOfInertia m q 0) :
    IsRigidMotion q := by
  sorry

/-- The moment of inertia of a system with positive masses is always non-negative. -/
@[category test, AMS 37 70]
theorem momentOfInertia_nonneg {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (q : ℝ → Configuration (Fin n)) (t : ℝ) :
    0 ≤ momentOfInertia m q t := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (le_of_lt (hm i)) (sq_nonneg _)

/-- **Lagrange's identity** for the moment of inertia:
$$I(t) = \frac{1}{2M} \sum_{i, j} m_i m_j \|q_i(t) - q_j(t)\|^2.$$ -/
@[category API, AMS 37 70]
theorem momentOfInertia_eq_pairwise_sum {n : ℕ} {m : Fin n → ℝ}
    (hM : ∑ i : Fin n, m i ≠ 0) (q : ℝ → Configuration (Fin n)) (t : ℝ) :
    momentOfInertia m q t =
      (2 * ∑ i : Fin n, m i)⁻¹ *
        ∑ i : Fin n, ∑ j : Fin n, m i * m j * ‖q t i - q t j‖ ^ 2 := by
  set c := Finset.univ.centerMass m (q t)
  set M := ∑ i : Fin n, m i
  have hsum_zero : ∑ i : Fin n, m i • (q t i - c) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    change (∑ i : Fin n, m i • q t i) - M • (M⁻¹ • ∑ i : Fin n, m i • q t i) = 0
    rw [smul_smul, mul_inv_cancel₀ hM, one_smul, sub_self]
  have hpair :
      ∑ i : Fin n, ∑ j : Fin n, m i * m j * ‖q t i - q t j‖ ^ 2 =
        2 * M * momentOfInertia m q t := by
    have hrewrite : ∀ i j : Fin n,
        m i * m j * ‖q t i - q t j‖ ^ 2 =
          m i * m j * ‖q t i - c‖ ^ 2 + m i * m j * ‖q t j - c‖ ^ 2 -
            2 * ⟪m i • (q t i - c), m j • (q t j - c)⟫ := by
      intro i j
      have hsub : q t i - q t j = (q t i - c) - (q t j - c) := by abel
      rw [hsub, norm_sub_sq_real, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    simp_rw [hrewrite, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 :
        ∑ i : Fin n, ∑ j : Fin n, m i * m j * ‖q t i - c‖ ^ 2 =
          M * momentOfInertia m q t := by
      have : ∀ i : Fin n,
          ∑ j : Fin n, m i * m j * ‖q t i - c‖ ^ 2 =
            (∑ j : Fin n, m j) * (m i * ‖q t i - c‖ ^ 2) := by
        intro i
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [this, ← Finset.mul_sum]
      rfl
    have h2 :
        ∑ i : Fin n, ∑ j : Fin n, m i * m j * ‖q t j - c‖ ^ 2 =
          M * momentOfInertia m q t := by
      rw [Finset.sum_comm]
      have : ∀ j : Fin n,
          ∑ i : Fin n, m i * m j * ‖q t j - c‖ ^ 2 =
            (∑ i : Fin n, m i) * (m j * ‖q t j - c‖ ^ 2) := by
        intro j
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      simp_rw [this, ← Finset.mul_sum]
      rfl
    have h3 :
        ∑ i : Fin n, ∑ j : Fin n, 2 * ⟪m i • (q t i - c), m j • (q t j - c)⟫ = 0 := by
      simp_rw [← Finset.mul_sum, ← inner_sum, ← sum_inner, hsum_zero, inner_zero_left, mul_zero]
    rw [h1, h2, h3]
    ring
  rw [hpair, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hM), one_mul]

/-- Conversely, every rigid motion automatically has constant moment of inertia. -/
@[category test, AMS 37 70]
theorem isRigidMotion_implies_constant_momentOfInertia {n : ℕ} {m : Fin n → ℝ}
    (hM : ∑ i : Fin n, m i ≠ 0) {q : ℝ → Configuration (Fin n)} (hrigid : IsRigidMotion q)
    (t : ℝ) :
    momentOfInertia m q t = momentOfInertia m q 0 := by
  rw [momentOfInertia_eq_pairwise_sum hM, momentOfInertia_eq_pairwise_sum hM]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hrigid i j t]

/-- Saari's conjecture holds trivially for $n = 1$. -/
@[category test, AMS 37 70]
theorem saari_conjecture_one_body (q : ℝ → Configuration (Fin 1)) :
    IsRigidMotion q := by
  intro i j t
  fin_cases i; fin_cases j
  simp

/-- Saari's conjecture holds for $n = 2$: constant moment of inertia implies constant mutual
distance for any two positive point masses. -/
@[category test, AMS 37 70]
theorem saari_conjecture_two_body {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i)
    {q : ℝ → Configuration (Fin 2)}
    (hconst : ∀ t : ℝ, momentOfInertia m q t = momentOfInertia m q 0) :
    IsRigidMotion q := by
  have hMpos : 0 < ∑ i : Fin 2, m i := by
    rw [Fin.sum_univ_two]
    linarith [hm 0, hm 1]
  have hM : ∑ i : Fin 2, m i ≠ 0 := ne_of_gt hMpos
  have hI : ∀ t : ℝ, momentOfInertia m q t =
      (m 0 * m 1 / ∑ i : Fin 2, m i) * ‖q t 0 - q t 1‖ ^ 2 := by
    intro t
    rw [momentOfInertia_eq_pairwise_sum hM]
    simp only [Fin.sum_univ_two, sub_self, norm_zero, sq, mul_zero, zero_add, add_zero]
    rw [norm_sub_rev (q t 1) (q t 0)]
    field_simp
    ring
  have hcoeff : 0 < m 0 * m 1 / ∑ i : Fin 2, m i :=
    div_pos (mul_pos (hm 0) (hm 1)) hMpos
  have hdist : ∀ t : ℝ, ‖q t 0 - q t 1‖ = ‖q 0 0 - q 0 1‖ := by
    intro t
    have hsq : ‖q t 0 - q t 1‖ ^ 2 = ‖q 0 0 - q 0 1‖ ^ 2 := by
      have ht := hconst t
      rw [hI t, hI 0] at ht
      exact mul_left_cancel₀ (ne_of_gt hcoeff) ht
    nlinarith [norm_nonneg (q t 0 - q t 1), norm_nonneg (q 0 0 - q 0 1)]
  intro i j t
  fin_cases i <;> fin_cases j
  · simp
  · exact hdist t
  · dsimp
    rw [norm_sub_rev, norm_sub_rev (q 0 1) (q 0 0)]
    exact hdist t
  · simp

end SaariConjecture
