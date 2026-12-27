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
# The Crossing Number Additivity Conjecture

One of the oldest open problems in knot theory (Problem 1.65 in Kirby's problem list) asks whether
the crossing number of classical knots in $\mathbb{R}^3$ is additive under connected sum:
$$c(K_1 \# K_2) = c(K_1) + c(K_2).$$

While subadditivity $c(K_1 \# K_2) \le c(K_1) + c(K_2)$ is immediate from taking minimal regular
projections separated by a plane, additivity is only known for special classes of knots (such as
alternating knots and torus knots). Even the weaker inequality $c(K_1) \le c(K_1 \# K_2)$ remains
open in general.

*References:*
* R. Kirby, *Problems in low-dimensional topology*, [Problem 1.65](https://aimath.org/~farmer/tmp/kirbyproblems.pdf#page=46).
* M. Lackenby, *The crossing number of composite knots*, J. Topol. **2** (2009), 747–768.
* C. Adams, *The Knot Book*, American Mathematical Society (2004).
-/

@[expose] public section

namespace CrossingNumberAdditivityConjecture

/-- Euclidean $3$-space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Euclidean $2$-space. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Orthogonal projection $\mathbb{R}^3 \to \mathbb{R}^2$ onto the $(x, y)$-plane. -/
noncomputable def projXY (p : R3) : R2 :=
  WithLp.toLp 2 ![p 0, p 1]

/-- $2 \times 2$ determinant of two planar vectors. -/
def det2 (u v : R2) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- A smooth oriented knot in $\mathbb{R}^3$, parametrized with period $1$. -/
structure SmoothKnot where
  param : ℝ → R3
  periodic : Function.Periodic param 1
  smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) param
  immersion : ∀ t, deriv param t ≠ 0
  injective_period : ∀ s t, param s = param t → ∃ k : ℤ, s = t + k

/-- A topological oriented knot in $\mathbb{R}^3$, parametrized with period $1$. -/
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

/-- Ambient isotopy of oriented knots in $\mathbb{R}^3$. -/
def AmbientIsotopic (K L : TopKnot) : Prop :=
  ∃ H : ℝ → R3 ≃ₜ R3,
    Continuous (fun p : ℝ × R3 => H p.1 p.2) ∧
      (∀ x, H 0 x = x) ∧
        ∀ t, H 1 (K.param t) = L.param t

/-- A tame oriented knot: a topological knot ambient isotopic to a smooth knot. -/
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

/-- Ambient isotopy equivalence relation on tame oriented knots. -/
def knotSetoid : Setoid TameKnot where
  r K L := AmbientIsotopic K.toTopKnot L.toTopKnot
  iseqv :=
    ⟨fun K => ambientIsotopic_refl K.toTopKnot,
     fun h => ambientIsotopic_symm h,
     fun h1 h2 => ambientIsotopic_trans h1 h2⟩

/-- Ambient isotopy classes of tame oriented knots in $\mathbb{R}^3$. -/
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

/-- The set of crossing parameter pairs $(s, t)$ with $0 \le s < t < 1$ of the $(x, y)$-projection
of a smooth knot. -/
def crossingPairs (K : SmoothKnot) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < 1 ∧ projXY (K.param p.1) = projXY (K.param p.2)}

/-- A smooth knot has a regular $(x, y)$-projection when the projected curve is a planar immersion
with finitely many self-intersections, all of which are transverse double points (no triple points). -/
def IsRegularProjection (K : SmoothKnot) : Prop :=
  (∀ t, deriv (projXY ∘ K.param) t ≠ 0) ∧
  (∀ p ∈ crossingPairs K,
    det2 (deriv (projXY ∘ K.param) p.1) (deriv (projXY ∘ K.param) p.2) ≠ 0) ∧
  (∀ t₁ t₂ t₃, 0 ≤ t₁ → t₁ < t₂ → t₂ < t₃ → t₃ < 1 →
    ¬ (projXY (K.param t₁) = projXY (K.param t₂) ∧ projXY (K.param t₂) = projXY (K.param t₃))) ∧
  (crossingPairs K).Finite

/-- The crossing number $c(K)$ of an oriented tame knot: the minimum number of crossings over all
regular planar projections of smooth representatives of $K$. -/
noncomputable def crossingNumber (K : Knot) : ℕ :=
  sInf {n : ℕ | ∃ S : SmoothKnot,
    Quotient.mk knotSetoid S.toTameKnot = K ∧ IsRegularProjection S ∧ (crossingPairs S).ncard = n}

/-- The shared vertical arc $\{(0, 0, z) : |z| \le 1\}$ in the separating plane $x = 0$. -/
def sharedArc : Set R3 :=
  {p | p 0 = 0 ∧ p 1 = 0 ∧ |p 2| ≤ 1}

/-- The open vertical arc $\{(0, 0, z) : |z| < 1\}$. -/
def openSharedArc : Set R3 :=
  {p | p 0 = 0 ∧ p 1 = 0 ∧ |p 2| < 1}

/-- Geometric connected sum $M = K \# L$ of oriented tame knots in $\mathbb{R}^3$:
there exist representatives $K' \in K$, $L' \in L$, $M' \in M$ such that $K'$ lies in
$\{x \le 0\}$ meeting $\{x = 0\}$ precisely in the oriented vertical segment from $(0,0,-1)$
to $(0,0,1)$, $L'$ lies in $\{x \ge 0\}$ meeting $\{x = 0\}$ precisely in the same segment
oriented from $(0,0,1)$ to $(0,0,-1)$, and $M'$ traverses the non-shared arc of $K'$ followed by
the non-shared arc of $L'$ with matching orientations. -/
def IsConnectedSum (K L M : Knot) : Prop :=
  ∃ (K' L' M' : TameKnot),
    Quotient.mk knotSetoid K' = K ∧
    Quotient.mk knotSetoid L' = L ∧
    Quotient.mk knotSetoid M' = M ∧
    (∀ t, K'.toTopKnot.param t 0 ≤ 0) ∧
    (∀ t, L'.toTopKnot.param t 0 ≥ 0) ∧
    (Set.range K'.toTopKnot.param ∩ {p : R3 | p 0 = 0} = sharedArc) ∧
    (Set.range L'.toTopKnot.param ∩ {p : R3 | p 0 = 0} = sharedArc) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      K'.toTopKnot.param t = WithLp.toLp 2 ![0, 0, 4 * t - 1]) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      L'.toTopKnot.param t = WithLp.toLp 2 ![0, 0, 1 - 4 * t]) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      M'.toTopKnot.param t = K'.toTopKnot.param (1 / 2 + t)) ∧
    (∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
      M'.toTopKnot.param t = L'.toTopKnot.param t)

/-- The standard unknot has empty crossing set in the $(x, y)$-projection. -/
@[category test, AMS 57]
theorem unknotSmooth_crossingPairs_empty : crossingPairs unknotSmooth = ∅ := by
  ext ⟨s, t⟩
  simp only [crossingPairs, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hs hst ht hproj
  have hcos : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) := by
    simpa [unknotSmooth, unknotParam, projXY] using congrArg (fun v : R2 => v 0) hproj
  have hsin : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) := by
    simpa [unknotSmooth, unknotParam, projXY] using congrArg (fun v : R2 => v 1) hproj
  have hdiff : Real.cos (2 * Real.pi * (s - t)) = 1 := by
    rw [mul_sub, Real.cos_sub, hcos, hsin]
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hdiff
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hst_eq : s - t = k := by
    apply mul_left_cancel₀ hpi
    linarith
  have hk_lt : (k : ℝ) < 0 := by linarith
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
  have hk1 : k < 0 := by exact_mod_cast hk_lt
  have hk2 : -1 < k := by exact_mod_cast hk_gt
  omega

/-- The standard unknot has a regular $(x, y)$-projection. -/
@[category test, AMS 57]
theorem unknotSmooth_isRegularProjection : IsRegularProjection unknotSmooth := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t h
    have hcos : HasDerivAt (fun s => Real.cos (2 * Real.pi * s))
        (-(Real.sin (2 * Real.pi * t) * (2 * Real.pi))) t := by
      simpa [id, mul_one] using ((hasDerivAt_id t).const_mul (2 * Real.pi)).cos
    have hsin : HasDerivAt (fun s => Real.sin (2 * Real.pi * s))
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
      simpa [id, mul_one] using ((hasDerivAt_id t).const_mul (2 * Real.pi)).sin
    have hdiff : DifferentiableAt ℝ (projXY ∘ unknotSmooth.param) t := by
      have hs : ContDiff ℝ (⊤ : WithTop ℕ∞) (projXY ∘ unknotSmooth.param) := by
        have : projXY ∘ unknotSmooth.param =
            fun s => WithLp.toLp 2 ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)] := by
          funext s; simp [projXY, unknotSmooth, unknotParam]
        rw [this]
        refine PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => ?_)
        fin_cases i
        · exact Real.contDiff_cos.comp (by fun_prop)
        · exact Real.contDiff_sin.comp (by fun_prop)
      exact (hs.differentiable (by simp)).differentiableAt
    have hcoord (i : Fin 2) :
        deriv (fun s => (projXY ∘ unknotSmooth.param) s i) t =
          (deriv (projXY ∘ unknotSmooth.param) t) i := by
      have hp := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp t hdiff.hasFDerivAt).hasDerivAt
      have hfun : (fun s => (projXY ∘ unknotSmooth.param) s i) =
          EuclideanSpace.proj i ∘ (projXY ∘ unknotSmooth.param) := rfl
      rw [hfun, hp.deriv]
      simp [fderiv_eq_smul_deriv]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hsin0 : Real.sin (2 * Real.pi * t) = 0 := by
      have hz0 : deriv (fun s => (projXY ∘ unknotSmooth.param) s 0) t = 0 := by
        simpa [h] using hcoord 0
      have : -(Real.sin (2 * Real.pi * t) * (2 * Real.pi)) = 0 := by
        simpa [Function.comp, projXY, unknotSmooth, unknotParam, hcos.deriv] using hz0
      have : Real.sin (2 * Real.pi * t) * (2 * Real.pi) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hpi
    have hcos0 : Real.cos (2 * Real.pi * t) = 0 := by
      have hz1 : deriv (fun s => (projXY ∘ unknotSmooth.param) s 1) t = 0 := by
        simpa [h] using hcoord 1
      have : Real.cos (2 * Real.pi * t) * (2 * Real.pi) = 0 := by
        simpa [Function.comp, projXY, unknotSmooth, unknotParam, hsin.deriv] using hz1
      exact (mul_eq_zero.1 this).resolve_right hpi
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t), hsin0, hcos0]
  · intro p hp
    rw [unknotSmooth_crossingPairs_empty] at hp
    exact hp.elim
  · intro t₁ t₂ t₃ h1 h12 h23 h3 ⟨h12eq, _⟩
    have hp : (t₁, t₂) ∈ crossingPairs unknotSmooth := ⟨h1, h12, lt_trans h23 h3, h12eq⟩
    rw [unknotSmooth_crossingPairs_empty] at hp
    exact hp
  · rw [unknotSmooth_crossingPairs_empty]
    exact Set.finite_empty

/-- Sanity check: the crossing number of the unknot is $0$. -/
@[category test, AMS 57]
theorem crossingNumber_unknot : crossingNumber unknot = 0 := by
  unfold crossingNumber
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  exact ⟨unknotSmooth, rfl, unknotSmooth_isRegularProjection, by
    rw [unknotSmooth_crossingPairs_empty]; simp⟩

/--
**The Crossing Number Additivity Conjecture.**

For any two oriented tame knots $K, L$ in $\mathbb{R}^3$ and their connected sum $M = K \# L$,
$$c(M) = c(K) + c(L).$$
-/
@[category research open, question, AMS 57]
theorem crossing_number_additivity_conjecture (K L M : Knot) (h : IsConnectedSum K L M) :
    crossingNumber M = crossingNumber K + crossingNumber L := by
  sorry

/--
**Monotonicity of crossing number under connected sum.**

For any two oriented tame knots $K, L$ in $\mathbb{R}^3$ and their connected sum $M = K \# L$,
$$c(K) \le c(M).$$
-/
@[category research open, AMS 57]
theorem crossing_number_connected_sum_ge_left (K L M : Knot) (h : IsConnectedSum K L M) :
    crossingNumber K ≤ crossingNumber M := by
  sorry

end CrossingNumberAdditivityConjecture
