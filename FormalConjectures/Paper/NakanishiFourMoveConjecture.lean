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
# Nakanishi's 4-Move Conjecture

In 1979, Yasutaka Nakanishi conjectured that every classical knot in $\mathbb{R}^3$ can be
reduced to the unknot by a finite sequence of $4$-moves. A $4$-move is a local tangle replacement
inside an embedded $3$-ball that replaces two trivial parallel arcs by a four-half-twist (two full
twists) tangle, or vice versa, while leaving the knot unchanged outside the ball.

*References:*
* Y. Nakanishi, *A note on unknotting number*, Math. Sem. Notes Kobe Univ. **9** (1981), 99–108.
* R. Kirby, *Problems in low-dimensional topology*, Problem 1.59(3).
* N. Askitas, *On $4$-equivalent knots*, Kobe J. Math. **16** (1999), 159–171, Fig. 1.
* F. Ali, *On Nakanishi's $4$-move conjecture*, arXiv:2612.33831, §1, Conjecture 1.1.
-/

@[expose] public section

namespace NakanishiFourMoveConjecture

/-- Euclidean $3$-space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A smooth knot in $\mathbb{R}^3$, parametrized with period $1$. -/
structure SmoothKnot where
  param : ℝ → R3
  periodic : Function.Periodic param 1
  smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) param
  immersion : ∀ t, deriv param t ≠ 0
  injective_period : ∀ s t, param s = param t → ∃ k : ℤ, s = t + k

/-- A topological knot in $\mathbb{R}^3$, parametrized with period $1$. -/
structure TopKnot where
  param : ℝ → R3
  periodic : Function.Periodic param 1
  continuous : Continuous param
  injective_period : ∀ s t, param s = param t → ∃ k : ℤ, s = t + k

/-- View a smooth knot as a topological knot. -/
def SmoothKnot.toTopKnot (K : SmoothKnot) : TopKnot where
  param := K.param
  periodic := K.periodic
  continuous := K.smooth.continuous
  injective_period := K.injective_period

/-- Ambient isotopy of knots in $\mathbb{R}^3$. -/
def AmbientIsotopic (K L : TopKnot) : Prop :=
  ∃ H : ℝ → R3 ≃ₜ R3,
    Continuous (fun p : ℝ × R3 => H p.1 p.2) ∧
      (∀ x, H 0 x = x) ∧
        ∀ t, H 1 (K.param t) = L.param t

/-- A tame knot: a topological knot ambient isotopic to a smooth knot. -/
structure TameKnot where
  toTopKnot : TopKnot
  tame : ∃ S : SmoothKnot, AmbientIsotopic toTopKnot S.toTopKnot

@[category test, AMS 57]
lemma ambientIsotopic_refl (K : TopKnot) : AmbientIsotopic K K :=
  ⟨fun _ => Homeomorph.refl R3, continuous_snd, fun _ => rfl, fun _ => rfl⟩

@[category test, AMS 57]
lemma ambientIsotopic_symm {K L : TopKnot} (h : AmbientIsotopic K L) : AmbientIsotopic L K := by
  obtain ⟨H, hcont, h0, h1⟩ := h
  refine ⟨fun t => (H (1 - t)).trans (H 1).symm, ?_, ?_, ?_⟩
  · exact (H 1).symm.continuous.comp
      (hcont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))
  · intro x; simp
  · intro t; simp [h0, ← h1 t]

@[category test, AMS 57]
lemma ambientIsotopic_trans {K L M : TopKnot}
    (hKL : AmbientIsotopic K L) (hLM : AmbientIsotopic L M) : AmbientIsotopic K M := by
  obtain ⟨H, hHc, hH0, hH1⟩ := hKL
  obtain ⟨G, hGc, hG0, hG1⟩ := hLM
  refine ⟨fun t => (H t).trans (G t), ?_, ?_, ?_⟩
  · exact (hGc.comp (continuous_fst.prodMk hHc)).congr fun _ => rfl
  · intro x; simp [hH0, hG0]
  · intro t; simp [hH1, hG1]

/-- Ambient isotopy equivalence relation on tame knots. -/
def knotSetoid : Setoid TameKnot where
  r K L := AmbientIsotopic K.toTopKnot L.toTopKnot
  iseqv :=
    ⟨fun K => ambientIsotopic_refl K.toTopKnot,
     fun h => ambientIsotopic_symm h,
     fun h1 h2 => ambientIsotopic_trans h1 h2⟩

/-- Ambient isotopy classes of tame knots in $\mathbb{R}^3$. -/
abbrev Knot := Quotient knotSetoid

/-- View a smooth knot as a tame knot. -/
def SmoothKnot.toTameKnot (K : SmoothKnot) : TameKnot :=
  ⟨K.toTopKnot, K, ambientIsotopic_refl K.toTopKnot⟩

/-- The standard unknot: the unit circle in the $(x, y)$-plane. -/
noncomputable def unknotParam (t : ℝ) : R3 :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0]

/-- The unknot as a smooth knot. -/
noncomputable def unknotSmooth : SmoothKnot where
  param := unknotParam
  periodic := by
    intro t
    simp [unknotParam, Real.cos_add, Real.sin_add, mul_add, Real.cos_two_pi, Real.sin_two_pi]
  smooth := by
    unfold unknotParam
    refine PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.comp (by fun_prop)
    · exact Real.contDiff_sin.comp (by fun_prop)
    · exact contDiff_const
  immersion := by
    intro t h
    have hcos : HasDerivAt (fun s => Real.cos (2 * Real.pi * s))
        (-(Real.sin (2 * Real.pi * t) * (2 * Real.pi))) t := by
      simpa [id, mul_one] using ((hasDerivAt_id t).const_mul (2 * Real.pi)).cos
    have hsin : HasDerivAt (fun s => Real.sin (2 * Real.pi * s))
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
      simpa [id, mul_one] using ((hasDerivAt_id t).const_mul (2 * Real.pi)).sin
    have hdiff : DifferentiableAt ℝ unknotParam t := by
      have hs : ContDiff ℝ (⊤ : WithTop ℕ∞) unknotParam := by
        unfold unknotParam
        refine PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => ?_)
        fin_cases i
        · exact Real.contDiff_cos.comp (by fun_prop)
        · exact Real.contDiff_sin.comp (by fun_prop)
        · exact contDiff_const
      exact (hs.differentiable (by simp)).differentiableAt
    have hcoord (i : Fin 3) : deriv (fun s => unknotParam s i) t = (deriv unknotParam t) i := by
      have hp := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp t hdiff.hasFDerivAt).hasDerivAt
      have hfun : (fun s => unknotParam s i) = EuclideanSpace.proj i ∘ unknotParam := rfl
      rw [hfun, hp.deriv]
      simp [fderiv_eq_smul_deriv]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hsin0 : Real.sin (2 * Real.pi * t) = 0 := by
      have hz0 : deriv (fun s => unknotParam s 0) t = 0 := by simpa [h] using hcoord 0
      have : -(Real.sin (2 * Real.pi * t) * (2 * Real.pi)) = 0 := by
        simpa [unknotParam, hcos.deriv] using hz0
      have : Real.sin (2 * Real.pi * t) * (2 * Real.pi) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hpi
    have hcos0 : Real.cos (2 * Real.pi * t) = 0 := by
      have hz1 : deriv (fun s => unknotParam s 1) t = 0 := by simpa [h] using hcoord 1
      have : Real.cos (2 * Real.pi * t) * (2 * Real.pi) = 0 := by
        simpa [unknotParam, hsin.deriv] using hz1
      exact (mul_eq_zero.1 this).resolve_right hpi
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t), hsin0, hcos0]
  injective_period := by
    intro s t h
    have hcos : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) := by
      simpa [unknotParam] using congrArg (fun v : R3 => v 0) h
    have hsin : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) := by
      simpa [unknotParam] using congrArg (fun v : R3 => v 1) h
    have hdiff : Real.cos (2 * Real.pi * (s - t)) = 1 := by
      rw [mul_sub, Real.cos_sub, hcos, hsin]
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hdiff
    refine ⟨k, ?_⟩
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpi
    linarith

/-- The unknot class. -/
noncomputable def unknot : Knot := Quotient.mk knotSetoid unknotSmooth.toTameKnot

/-- Half-length $\sqrt{3}/2$ of the $x$-interval inside the unit $3$-ball at radius $1/2$ from the
$x$-axis. -/
noncomputable def tangleHalfLen : ℝ := Real.sqrt 3 / 2

/-- The $0$-tangle inside the closed unit $3$-ball: two parallel straight strands
$(u, \pm 1/2, 0)$ for $u \in [-\sqrt{3}/2, \sqrt{3}/2]$. -/
def zeroTangle : Set R3 :=
  {p | ∃ u ∈ Set.Icc (-tangleHalfLen) tangleHalfLen,
    p = WithLp.toLp 2 ![u, (1 / 2 : ℝ), 0] ∨ p = WithLp.toLp 2 ![u, -(1 / 2 : ℝ), 0]}

/-- The $4$-half-twist (two full twists) tangle inside the closed unit $3$-ball, connecting the
same four boundary points $(\pm \sqrt{3}/2, \pm 1/2, 0)$ on the unit sphere. -/
def fourTwistTangle : Set R3 :=
  {p | ∃ u ∈ Set.Icc (-tangleHalfLen) tangleHalfLen,
    let θ := 4 * Real.pi * (u / Real.sqrt 3 + 1 / 2)
    p = WithLp.toLp 2 ![u, (1 / 2 : ℝ) * Real.cos θ, (1 / 2 : ℝ) * Real.sin θ] ∨
    p = WithLp.toLp 2 ![u, -(1 / 2 : ℝ) * Real.cos θ, -(1 / 2 : ℝ) * Real.sin θ]}

/-- A directed $4$-move replaces the $0$-tangle inside the unit $3$-ball by the $4$-half-twist
tangle while leaving the knot unchanged outside the open unit $3$-ball. -/
def SingleFourMoveDirected (K L : Knot) : Prop :=
  ∃ (K' L' : TameKnot),
    Quotient.mk knotSetoid K' = K ∧
    Quotient.mk knotSetoid L' = L ∧
    (Set.range K'.toTopKnot.param ∩ {p : R3 | 1 ≤ ‖p‖} =
      Set.range L'.toTopKnot.param ∩ {p : R3 | 1 ≤ ‖p‖}) ∧
    (Set.range K'.toTopKnot.param ∩ {p : R3 | ‖p‖ ≤ 1} = zeroTangle) ∧
    (Set.range L'.toTopKnot.param ∩ {p : R3 | ‖p‖ ≤ 1} = fourTwistTangle)

/-- Two knots differ by a single $4$-move if one is obtained from the other by inserting or
removing four half-twists inside a $3$-ball. -/
def SingleFourMove (K L : Knot) : Prop :=
  SingleFourMoveDirected K L ∨ SingleFourMoveDirected L K

@[category test, AMS 57]
lemma singleFourMove_symm {K L : Knot} (h : SingleFourMove K L) : SingleFourMove L K :=
  h.symm

/-- Two knots are $4$-move equivalent if they are connected by a finite sequence of $4$-moves. -/
def FourMoveEquiv : Knot → Knot → Prop :=
  Relation.ReflTransGen SingleFourMove

/-- Sanity check: both the $0$-tangle and the $4$-half-twist tangle lie inside the closed unit
$3$-ball. -/
@[category test, AMS 57]
theorem fourTwistTangle_subset_closedBall :
    fourTwistTangle ⊆ {p : R3 | ‖p‖ ≤ 1} := by
  rintro p ⟨u, ⟨hu1, hu2⟩, hp⟩
  have hu_sq : u ^ 2 ≤ 3 / 4 := by
    have hlen : tangleHalfLen ^ 2 = 3 / 4 := by
      unfold tangleHalfLen
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [sq_nonneg (tangleHalfLen - u), sq_nonneg (u + tangleHalfLen)]
  have hnorm_sq : ‖p‖ ^ 2 ≤ 1 := by
    rcases hp with rfl | rfl <;>
    · rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
      nlinarith [Real.cos_sq_add_sin_sq (4 * Real.pi * (u / Real.sqrt 3 + 1 / 2))]
  change ‖p‖ ≤ 1
  nlinarith [norm_nonneg p]

/--
**Nakanishi's 4-Move Conjecture.**

Every tame knot in $\mathbb{R}^3$ can be reduced to the unknot by a finite sequence of $4$-moves.
-/
@[category research open, AMS 57]
theorem nakanishi_four_move_conjecture : ∀ K : Knot, FourMoveEquiv K unknot := by
  sorry

/--
**Equivalent form of Nakanishi's 4-Move Conjecture.**

Any two tame knots in $\mathbb{R}^3$ are $4$-move equivalent.
-/
@[category research open, AMS 57]
theorem nakanishi_all_knots_four_move_equivalent : ∀ K L : Knot, FourMoveEquiv K L := by
  sorry

@[category test, AMS 57]
theorem fourMoveEquiv_refl (K : Knot) : FourMoveEquiv K K :=
  Relation.ReflTransGen.refl

@[category test, AMS 57]
theorem fourMoveEquiv_symm {K L : Knot} (h : FourMoveEquiv K L) : FourMoveEquiv L K := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (singleFourMove_symm hstep)) ih

@[category test, AMS 57]
theorem fourMoveEquiv_trans {K L M : Knot}
    (hKL : FourMoveEquiv K L) (hLM : FourMoveEquiv L M) : FourMoveEquiv K M :=
  Relation.ReflTransGen.trans hKL hLM

@[category test, AMS 57]
theorem unknot_fourMoveEquiv_unknot : FourMoveEquiv unknot unknot :=
  fourMoveEquiv_refl unknot

@[category test, AMS 57]
theorem nakanishi_iff_all_equivalent :
    (∀ K : Knot, FourMoveEquiv K unknot) ↔ (∀ K L : Knot, FourMoveEquiv K L) := by
  constructor
  · intro h K L
    exact fourMoveEquiv_trans (h K) (fourMoveEquiv_symm (h L))
  · intro h K
    exact h K unknot

end NakanishiFourMoveConjecture
