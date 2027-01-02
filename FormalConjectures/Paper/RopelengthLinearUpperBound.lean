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
# The ropelength linear upper-bound conjecture

It is conjectured that the ropelength of a knot is bounded by a constant multiple of its crossing
number. The unknot has crossing number zero and positive ropelength, so the bound is stated for
knots of positive crossing number. Diao, Ernst, Pór, and Ziegler proved the almost-linear bound
$O(\operatorname{Cr}(K)\log^5\operatorname{Cr}(K))$. Diao (2024) proved a linear lower bound for
alternating knots, $R(K) \ge b_0\operatorname{Cr}(K)$ for a universal constant $b_0 > 0$.
The linear bound remains open.

*References:*
* Y. Diao, C. Ernst, A. Pór, and U. Ziegler, *The ropelengths of knots are almost linear in terms
  of their crossing numbers*, J. Knot Theory Ramifications 28 (2019).
* Y. Diao, *The ropelength conjecture of alternating knots*, Math. Proc. Cambridge Philos. Soc.
  177 (2024), 367–369, arXiv:2208.00123.
* Wikipedia, *Ropelength*, status as of 8 December 2026.
-/

@[expose] public section

open scoped Real ENNReal

namespace RopelengthLinearUpperBound

/-- Ambient Euclidean space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A tame knot: a $C^2$ embedded circle in $\mathbb{R}^3$. The $C^2$ regularity ensures that
every tame knot has positive reach, hence positive thickness. -/
structure TameKnot where
  param : ℝ → R3
  periodic : Function.Periodic param (2 * π)
  smooth : ContDiff ℝ 2 param
  immersion : ∀ t, deriv param t ≠ 0
  injective_period : ∀ s t, param s = param t → ∃ k : ℤ, s = t + k * (2 * π)

/-- The image curve of a tame knot. -/
def curve (K : TameKnot) : Set R3 :=
  Set.range K.param

/-- An ambient isotopy is a continuous family of homeomorphisms of $\mathbb{R}^3$ starting at the identity. -/
structure AmbientIsotopy where
  toFun : ℝ → R3 → R3
  invFun : ℝ → R3 → R3
  continuous_toFun : Continuous (fun p : ℝ × R3 => toFun p.1 p.2)
  continuous_invFun : Continuous (fun p : ℝ × R3 => invFun p.1 p.2)
  left_inv : ∀ t x, invFun t (toFun t x) = x
  right_inv : ∀ t x, toFun t (invFun t x) = x
  map_zero : ∀ x, toFun 0 x = x

/-- Ambient isotopy of tame knots. -/
def AmbientIsotopic (K L : TameKnot) : Prop :=
  ∃ H : AmbientIsotopy, ∀ t, H.toFun 1 (K.param t) = L.param t

/-- The identity ambient isotopy. -/
def AmbientIsotopy.refl : AmbientIsotopy where
  toFun := fun _ x => x
  invFun := fun _ x => x
  continuous_toFun := continuous_snd
  continuous_invFun := continuous_snd
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  map_zero := fun _ => rfl

/-- The reverse of an ambient isotopy. -/
def AmbientIsotopy.symm (H : AmbientIsotopy) : AmbientIsotopy where
  toFun := H.invFun
  invFun := H.toFun
  continuous_toFun := H.continuous_invFun
  continuous_invFun := H.continuous_toFun
  left_inv := H.right_inv
  right_inv := H.left_inv
  map_zero := by
    intro x
    simpa [H.map_zero] using H.left_inv 0 x

/-- Concatenation of ambient isotopies. -/
noncomputable def AmbientIsotopy.trans (H G : AmbientIsotopy) : AmbientIsotopy where
  toFun := fun t x => if t ≤ 1 / 2 then H.toFun (2 * t) x else G.toFun (2 * t - 1) (H.toFun 1 x)
  invFun := fun t x =>
    if t ≤ 1 / 2 then H.invFun (2 * t) x else H.invFun 1 (G.invFun (2 * t - 1) x)
  continuous_toFun := by
    refine Continuous.if_le
      (H.continuous_toFun.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
      (G.continuous_toFun.comp
        (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
          (H.continuous_toFun.comp (continuous_const.prodMk continuous_snd))))
      continuous_fst continuous_const ?_
    intro p hp
    have htime : (2 * p.1 - 1) = 0 := by linarith
    have htwo : 2 * p.1 = 1 := by linarith
    simp [htwo, G.map_zero]
  continuous_invFun := by
    refine Continuous.if_le
      (H.continuous_invFun.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
      (H.continuous_invFun.comp
        (continuous_const.prodMk
          (G.continuous_invFun.comp
            (((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd))))
      continuous_fst continuous_const ?_
    intro p hp
    have htime : (2 * p.1 - 1) = 0 := by linarith
    have htwo : 2 * p.1 = 1 := by linarith
    have hinv0 : G.invFun 0 p.2 = p.2 := by
      simpa [G.map_zero] using G.left_inv 0 p.2
    simp [htwo, hinv0]
  left_inv := by
    intro t x
    by_cases ht : t ≤ 1 / 2
    · rw [ite_eq_left ht, ite_eq_left ht, H.left_inv]
    · rw [ite_eq_right ht, ite_eq_right ht, G.left_inv, H.left_inv]
  right_inv := by
    intro t x
    by_cases ht : t ≤ 1 / 2
    · rw [ite_eq_left ht, ite_eq_left ht, H.right_inv]
    · rw [ite_eq_right ht, ite_eq_right ht, H.right_inv, G.right_inv]
  map_zero := by
    intro x
    simp [H.map_zero]

/-- Ambient isotopy is an equivalence relation on tame knots. -/
def knotSetoid : Setoid TameKnot where
  r := AmbientIsotopic
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro K
      exact ⟨AmbientIsotopy.refl, fun _ => rfl⟩
    · intro K L h
      rcases h with ⟨H, hH⟩
      refine ⟨H.symm, fun t => ?_⟩
      -- The reverse isotopy sends `L` back to `K`.
      have hL : H.toFun 1 (K.param t) = L.param t := hH t
      simp [AmbientIsotopy.symm, ← hL, H.left_inv]
    · intro K L M hKL hLM
      rcases hKL with ⟨H, hH⟩
      rcases hLM with ⟨G, hG⟩
      refine ⟨H.trans G, fun t => ?_⟩
      have hhalf : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
      change (if (1 : ℝ) ≤ 1 / 2 then H.toFun (2 * 1) (K.param t)
        else G.toFun (2 * 1 - 1) (H.toFun 1 (K.param t))) = M.param t
      rw [ite_eq_right hhalf]
      norm_num
      rw [hH, hG]

/-- A knot type is an ambient-isotopy class of tame knots. -/
abbrev Knot := Quotient knotSetoid

/-- The length of a tame knot. -/
noncomputable def curveLength (K : TameKnot) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * π), ‖deriv K.param t‖

/-- A point has a unique nearest point on the curve. -/
def UniqueNearest (K : TameKnot) (x : R3) : Prop :=
  ∃! p : R3, p ∈ curve K ∧ dist x p = ⨅ q : curve K, dist x q

/-- The open tubular `r`-neighborhood is embedded when every interior point has a unique nearest
point on the curve. -/
def EmbeddedTube (K : TameKnot) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ x : R3, (∃ p ∈ curve K, dist x p < r) → UniqueNearest K x

/-- Thickness is the reach: the supremum of radii of embedded open tubular neighborhoods. -/
noncomputable def thickness (K : TameKnot) : ℝ :=
  sSup {r | EmbeddedTube K r}

/-- Ropelength of a curve is length divided by thickness. -/
noncomputable def curveRopelength (K : TameKnot) : ℝ :=
  curveLength K / thickness K

/-- Ropelength of a knot is the infimum of curve ropelengths over its representatives of positive
thickness. It takes values in $\mathbb{R}_{\ge 0} \cup \{\infty\}$, so that the infimum of an
empty set is $\infty$ rather than the junk value $0$ of the real infimum. -/
noncomputable def ropelength (K : Knot) : ℝ≥0∞ :=
  sInf {L : ℝ≥0∞ | ∃ T : TameKnot, Quotient.mk knotSetoid T = K ∧ 0 < thickness T ∧
    L = ENNReal.ofReal (curveRopelength T)}

/-- Orthogonal projection along a nonzero direction. -/
noncomputable def project (v : R3) (x : R3) : R3 :=
  x - (inner ℝ x v / ‖v‖ ^ 2) • v

/-- A regular projection has only finitely many transverse double points and no vanishing tangent. -/
def IsRegularProjection (K : TameKnot) (v : R3) : Prop :=
  v ≠ 0 ∧
    (∀ t, project v (deriv K.param t) ≠ 0) ∧
      Set.Finite {p : ℝ × ℝ |
        0 ≤ p.1 ∧ p.1 < 2 * π ∧ 0 ≤ p.2 ∧ p.2 < 2 * π ∧ p.1 < p.2 ∧
          project v (K.param p.1) = project v (K.param p.2)} ∧
        ∀ s t,
          0 ≤ s → s < 2 * π → 0 ≤ t → t < 2 * π → s < t →
            project v (K.param s) = project v (K.param t) →
              LinearIndependent ℝ
                  ![project v (deriv K.param s), project v (deriv K.param t)] ∧
                ¬ ∃ u, 0 ≤ u ∧ u < 2 * π ∧ u ≠ s ∧ u ≠ t ∧
                  project v (K.param u) = project v (K.param s)

/-- The number of crossings in a regular projection. -/
noncomputable def projectionCrossings (K : TameKnot) (v : R3) : ℕ :=
  Set.ncard {p : ℝ × ℝ |
    0 ≤ p.1 ∧ p.1 < 2 * π ∧ 0 ≤ p.2 ∧ p.2 < 2 * π ∧ p.1 < p.2 ∧
      project v (K.param p.1) = project v (K.param p.2)}

/-- Crossing number is the minimum number of crossings in a regular projection of a representative. -/
noncomputable def crossingNumber (K : Knot) : ℕ :=
  sInf {n | ∃ (T : TameKnot) (v : R3),
    Quotient.mk knotSetoid T = K ∧ IsRegularProjection T v ∧ projectionCrossings T v = n}

/--
**The ropelength linear upper-bound conjecture.**

There is a constant `C > 0` such that every knot of positive crossing number satisfies
$L(K) \le C \cdot \operatorname{Cr}(K)$.
-/
@[category research open, AMS 57]
theorem ropelength_linear_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Knot, 1 ≤ crossingNumber K →
      ropelength K ≤ ENNReal.ofReal (C * crossingNumber K) := by
  sorry

/-- Thickness is nonnegative. -/
@[category test, AMS 57]
theorem thickness_nonneg (K : TameKnot) : 0 ≤ thickness K :=
  Real.sSup_nonneg fun _ hr => hr.1

/-- Curve ropelength is nonnegative when the thickness is positive. -/
@[category test, AMS 57]
theorem curveRopelength_nonneg (K : TameKnot) (hL : 0 ≤ curveLength K) (hτ : 0 < thickness K) :
    0 ≤ curveRopelength K :=
  div_nonneg hL hτ.le

/-- Ambient isotopy is reflexive. -/
@[category test, AMS 57]
theorem ambientIsotopic_refl (K : TameKnot) : AmbientIsotopic K K :=
  ⟨AmbientIsotopy.refl, fun _ => rfl⟩

/-- The standard unit circle in the coordinate plane. -/
noncomputable def unknotParam (t : ℝ) : R3 :=
  EuclideanSpace.single 0 (Real.cos t) + EuclideanSpace.single 1 (Real.sin t)

/-- The standard circle parametrization in scaled-basis form. -/
@[category test, AMS 57]
lemma unknotParam_eq :
    unknotParam = fun t =>
      Real.cos t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Real.sin t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  funext t
  ext i
  fin_cases i <;> simp [unknotParam, EuclideanSpace.single]

/-- Derivative of the standard circle. -/
@[category test, AMS 57]
lemma deriv_unknotParam (t : ℝ) :
    deriv unknotParam t =
      (-Real.sin t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Real.cos t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  have hcos : HasDerivAt (fun t => Real.cos t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      ((-Real.sin t) • EuclideanSpace.single 0 1) t :=
    (Real.hasDerivAt_cos t).smul_const _
  have hsin : HasDerivAt (fun t => Real.sin t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (Real.cos t • EuclideanSpace.single 1 1) t :=
    (Real.hasDerivAt_sin t).smul_const _
  rw [unknotParam_eq]
  exact (hcos.add hsin).deriv

/-- The standard circle has positive length. -/
@[category test, AMS 57]
theorem unknot_length_pos : 0 < ∫ t in (0 : ℝ)..(2 * π), ‖deriv unknotParam t‖ := by
  have hnorm : ∀ t, ‖deriv unknotParam t‖ = 1 := by
    intro t
    rw [deriv_unknotParam]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sin_sq_add_cos_sq]
  simp [hnorm]
  positivity

/-- A regular projection of the standard circle along the third axis has no crossings. -/
@[category test, AMS 57]
theorem unknot_projection_crossings_zero :
    projectionCrossings
      { param := unknotParam
        periodic := by
          intro t
          simp [unknotParam, Real.cos_add_two_pi, Real.sin_add_two_pi]
        smooth := by
          rw [unknotParam_eq]
          exact (Real.contDiff_cos.smul contDiff_const).add
            (Real.contDiff_sin.smul contDiff_const)
        immersion := by
          intro t ht
          have hcoord0 := congrArg (fun x : R3 => x.ofLp 0) (deriv_unknotParam t ▸ ht)
          have hcoord1 := congrArg (fun x : R3 => x.ofLp 1) (deriv_unknotParam t ▸ ht)
          simp [EuclideanSpace.single] at hcoord0 hcoord1
          have : Real.sin t ^ 2 + Real.cos t ^ 2 = 0 := by
            nlinarith
          simp [Real.sin_sq_add_cos_sq] at this
        injective_period := by
          intro s t hst
          have hcos : Real.cos s = Real.cos t := by
            simpa [unknotParam] using congrArg (fun x : R3 => x.ofLp 0) hst
          have hsin : Real.sin s = Real.sin t := by
            simpa [unknotParam] using congrArg (fun x : R3 => x.ofLp 1) hst
          have hdiff : Real.cos (s - t) = 1 := by
            rw [Real.cos_sub, hcos, hsin]
            nlinarith [Real.sin_sq_add_cos_sq t]
          obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (s - t)).1 hdiff
          exact ⟨k, by linarith⟩ }
      (EuclideanSpace.single 2 1) = 0 := by
  classical
  have hempty :
      {p : ℝ × ℝ |
        0 ≤ p.1 ∧ p.1 < 2 * π ∧ 0 ≤ p.2 ∧ p.2 < 2 * π ∧ p.1 < p.2 ∧
          project (EuclideanSpace.single 2 1) (unknotParam p.1) =
            project (EuclideanSpace.single 2 1) (unknotParam p.2)} = ∅ := by
    ext p
    constructor
    · intro hp
      have hcos : Real.cos p.1 = Real.cos p.2 := by
        have := congrArg (fun x : R3 => x.ofLp 0) hp.2.2.2.2.2
        simpa [project, unknotParam] using this
      have hsin : Real.sin p.1 = Real.sin p.2 := by
        have := congrArg (fun x : R3 => x.ofLp 1) hp.2.2.2.2.2
        simpa [project, unknotParam] using this
      have hdiff : Real.cos (p.1 - p.2) = 1 := by
        rw [Real.cos_sub, hcos, hsin]
        nlinarith [Real.sin_sq_add_cos_sq p.2]
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (p.1 - p.2)).1 hdiff
      have hk0 : k = 0 := by
        have hlt : |p.1 - p.2| < 2 * π := by
          rw [abs_sub_lt_iff]
          constructor <;> linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, Real.pi_pos]
        have hklt : |(k : ℝ)| < 1 := by
          have habs : |(k : ℝ) * (2 * π)| < 2 * π := by
            simpa [hk, abs_mul, abs_of_pos Real.two_pi_pos] using hlt
          rw [abs_mul, abs_of_pos Real.two_pi_pos] at habs
          nlinarith [Real.pi_pos]
        have hkabs : |k| < 1 := by exact_mod_cast hklt
        exact Int.abs_lt_one_iff.mp hkabs
      have : p.1 = p.2 := by
        have := hk
        simp [hk0] at this
        linarith
      exact (lt_irrefl p.1 (this ▸ hp.2.2.2.2.1)).elim
    · intro hp
      exact hp.elim
  simp [projectionCrossings, hempty]

end RopelengthLinearUpperBound
