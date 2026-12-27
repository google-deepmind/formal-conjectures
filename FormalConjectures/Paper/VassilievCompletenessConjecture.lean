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
# Vassiliev's completeness conjecture

Vassiliev conjectured that finite-type knot invariants separate oriented knots in $S^3$. A weaker
form asks only that they detect the unknot. Finite-type invariants include the coefficients of the
Conway and Jones polynomials. Whether they distinguish every pair of knots remains open.

*References:*
* V. A. Vassiliev, *Cohomology of knot spaces*, Adv. Soviet Math. **1** (1990), 23–69.
* D. Bar-Natan, *On the Vassiliev knot invariants*, Topology **34** (1995), 423–472.
* S. Chmutov, S. Duzhin, and J. Mostovoy, *Introduction to Vassiliev Knot Invariants*,
  Cambridge University Press, 2012.
-/

@[expose] public section

open scoped BigOperators

namespace VassilievCompletenessConjecture

/-- Euclidean $3$-space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A smooth oriented knot, parametrized with period $1$. -/
structure SmoothKnot where
  param : ℝ → R3
  periodic : Function.Periodic param 1
  smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) param
  immersion : ∀ t, deriv param t ≠ 0
  injective_period : ∀ s t, param s = param t → ∃ k : ℤ, s = t + k

/-- Ambient isotopy of oriented knots. -/
def AmbientIsotopic (K L : SmoothKnot) : Prop :=
  ∃ H : ℝ → R3 ≃ₜ R3,
    Continuous (fun p : ℝ × R3 => H p.1 p.2) ∧
      (∀ x, H 0 x = x) ∧
        ∀ t, H 1 (K.param t) = L.param t

@[category test, AMS 57]
lemma ambientIsotopic_refl (K : SmoothKnot) : AmbientIsotopic K K :=
  ⟨fun _ => Homeomorph.refl R3, continuous_snd, fun _ => rfl, fun _ => rfl⟩

@[category test, AMS 57]
lemma ambientIsotopic_symm {K L : SmoothKnot} (h : AmbientIsotopic K L) : AmbientIsotopic L K := by
  obtain ⟨H, hcont, h0, h1⟩ := h
  refine ⟨fun t => (H (1 - t)).trans (H 1).symm, ?_, ?_, ?_⟩
  · exact (H 1).symm.continuous.comp
      (hcont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))
  · intro x
    simp
  · intro t
    simp [h0, ← h1 t]

@[category test, AMS 57]
lemma ambientIsotopic_trans {K L M : SmoothKnot}
    (hKL : AmbientIsotopic K L) (hLM : AmbientIsotopic L M) : AmbientIsotopic K M := by
  obtain ⟨H, hHc, hH0, hH1⟩ := hKL
  obtain ⟨G, hGc, hG0, hG1⟩ := hLM
  refine ⟨fun t => (H t).trans (G t), ?_, ?_, ?_⟩
  · exact (hGc.comp ((continuous_fst).prodMk (hHc))).congr fun p => rfl
  · intro x
    simp [hH0, hG0]
  · intro t
    simp [hH1, hG1]

/-- Oriented knot types. -/
def knotSetoid : Setoid SmoothKnot where
  r := AmbientIsotopic
  iseqv := ⟨ambientIsotopic_refl, ambientIsotopic_symm, ambientIsotopic_trans⟩

/-- Ambient isotopy classes of oriented knots. -/
abbrev Knot := Quotient knotSetoid

noncomputable instance : DecidableEq Knot := Classical.decEq Knot

/-- The unknot, realized as the unit circle in the first two coordinates. -/
noncomputable def unknotParam (t : ℝ) : R3 :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0]


/-- The standard cross product in $\mathbb{R}^3$. -/
noncomputable def crossProduct (u v : R3) : R3 :=
  WithLp.toLp 2
    ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Parameter `t` lies within distance `r` of `c` modulo period `1`. -/
def NearParam (c r t : ℝ) : Prop :=
  ∃ k : ℤ, |t - (c + k)| < r

/-- A smooth cutoff on the circle: `ψ (sin (π (t - c)))`. It is periodic, equals `1` at `c`,
and is supported where `|sin (π (t - c))|` is smaller than the outer radius of `ψ`. -/
noncomputable def circleBump (ψ : ContDiffBump (0 : ℝ)) (c t : ℝ) : ℝ :=
  ψ (Real.sin (Real.pi * (t - c)))

/-- The normal vector `γ'(p.1) × γ'(p.2)` at a double point with preimages `p.1` and `p.2`. -/
noncomputable def crossingNormal (γ : ℝ → R3) (p : ℝ × ℝ) : R3 :=
  crossProduct (deriv γ p.1) (deriv γ p.2)

/-- `+1` for the positive resolution (`false`) and `-1` for the negative resolution (`true`). -/
def resolutionSign (b : Bool) : ℝ :=
  if b then -1 else 1

/-- The standard local push-off of a singular parametrization. Near the first preimage of each
double point the curve is moved by `+δᵢ` in the normal direction, and near the second preimage by
`-δᵢ`, with the direction reversed for a negative resolution. -/
noncomputable def standardPushOff {m : ℕ} (γ : ℝ → R3) (dp : Fin m → ℝ × ℝ)
    (ψ : Fin m → ContDiffBump (0 : ℝ)) (δ : Fin m → ℝ) (ε : Fin m → Bool) (t : ℝ) : R3 :=
  γ t + ∑ i : Fin m,
    (resolutionSign (ε i) * δ i *
        (circleBump (ψ i) (dp i).1 t - circleBump (ψ i) (dp i).2 t)) •
      crossingNormal γ (dp i)

/-- The ruled strip through the strand at parameter `c`, in the direction `n`, is embedded for
parameters within `ρ` of `c` and displacements of size at most `δ`. A graph over such a strip
cannot carry a local knot. -/
def StripEmbedded (γ : ℝ → R3) (c : ℝ) (n : R3) (ρ δ : ℝ) : Prop :=
  ∀ t₁ t₂ s₁ s₂ : ℝ,
    NearParam c ρ t₁ → NearParam c ρ t₂ → |s₁| ≤ δ → |s₂| ≤ δ →
      γ t₁ + s₁ • n = γ t₂ + s₂ • n → (∃ k : ℤ, t₁ = t₂ + k) ∧ s₁ = s₂

/-- Ambient isotopy of the images of two knots, fixing every point outside `U`. -/
def AmbientIsotopicRel (U : Set R3) (K L : SmoothKnot) : Prop :=
  ∃ H : ℝ → R3 ≃ₜ R3,
    Continuous (fun p : ℝ × R3 => H p.1 p.2) ∧
      (∀ x, H 0 x = x) ∧
        (∀ s x, x ∉ U → H s x = x) ∧
          H 1 '' Set.range K.param = Set.range L.param

/-- The union of the open balls `B(centers i, ρ i)`. -/
noncomputable def ballUnion {m : ℕ} (centers : Fin m → R3) (ρ : Fin m → ℝ) : Set R3 :=
  ⋃ i, Metric.ball (centers i) (ρ i)

/-- A smooth singular knot with `m` transverse double points and its $2^m$ local positive and
negative crossing resolutions (following Bar-Natan §1.3 and Chmutov–Duzhin–Mostovoy §§3.1.2, 3.2.1).
Here `ε i = false` denotes the positive resolution and `ε i = true` denotes the negative
resolution at the `i`-th double point. -/
structure SingularKnot (m : ℕ) where
  param : ℝ → R3
  periodic : Function.Periodic param 1
  smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) param
  immersion : ∀ t, deriv param t ≠ 0
  /-- Ordered parameter pairs $(t_1, t_2) \in [0, 1)^2$ of the `m` transverse double points. -/
  doublePoint : Fin m → ℝ × ℝ
  doublePoint_mem : ∀ i, 0 ≤ (doublePoint i).1 ∧ (doublePoint i).1 < (doublePoint i).2 ∧
    (doublePoint i).2 < 1
  /-- Each double point is an actual self-intersection of the immersion. -/
  doublePoint_eq : ∀ i, param (doublePoint i).1 = param (doublePoint i).2
  /-- The two tangent vectors at each double point are linearly independent (transverse). -/
  doublePoint_transverse : ∀ i,
    crossProduct (deriv param (doublePoint i).1) (deriv param (doublePoint i).2) ≠ 0
  /-- Distinct double points have distinct images in $\mathbb{R}^3$ (no triple points). -/
  doublePoint_disjoint : ∀ i j, i ≠ j → param (doublePoint i).1 ≠ param (doublePoint j).1
  /-- The listed double points account for all self-intersections of the immersion. -/
  only_doublePoints : ∀ s t, 0 ≤ s → s < t → t < 1 → param s = param t →
    ∃ i, (s, t) = doublePoint i
  /-- Radius of the pairwise disjoint parameter neighborhoods in which resolutions may differ. -/
  rad : ℝ
  rad_pos : 0 < rad
  rad_disjoint : ∀ i j t,
    (NearParam (doublePoint i).1 rad t → NearParam (doublePoint j).2 rad t → False) ∧
    (i ≠ j → NearParam (doublePoint i).1 rad t → NearParam (doublePoint j).1 rad t → False) ∧
    (i ≠ j → NearParam (doublePoint i).2 rad t → NearParam (doublePoint j).2 rad t → False)
  /-- The $2^m$ local resolutions of the singular knot. -/
  resolution : (Fin m → Bool) → SmoothKnot
  /-- Outside the small neighborhoods of the double points, every resolution agrees with `param`. -/
  resolves_outside : ∀ ε t,
    (∀ i, ¬ NearParam (doublePoint i).1 rad t ∧ ¬ NearParam (doublePoint i).2 rad t) →
    (resolution ε).param t = param t
  /-- Each resolution depends only on the sign `ε i` inside the neighborhood of double point `i`. -/
  resolves_local : ∀ ε₁ ε₂ i t, ε₁ i = ε₂ i →
    (NearParam (doublePoint i).1 rad t ∨ NearParam (doublePoint i).2 rad t) →
    (resolution ε₁).param t = (resolution ε₂).param t
  /-- Positive (`false`) and negative (`true`) crossing signs determined by the oriented frame
  $(v_1, v_2, p_1 - p_2)$ at each double point. -/
  resolves_sign : ∀ ε i,
    let n := crossProduct (deriv param (doublePoint i).1) (deriv param (doublePoint i).2)
    let d := (resolution ε).param (doublePoint i).1 - (resolution ε).param (doublePoint i).2
    if ε i = false then 0 < inner ℝ n d else inner ℝ n d < 0
  /-- Each resolution agrees with the singular knot outside a union of small balls, one around
  each double point, and is ambient-isotopic, relative to the exterior of those balls, to the
  standard normal push-off of the corresponding signs. The balls meet the singular knot only
  along the two strands of their own double point, and the push-off stays on embedded ruled
  strips, so a resolution cannot carry an extra local knot. -/
  resolves_standard : ∀ ε,
    ∃ (ψ : Fin m → ContDiffBump (0 : ℝ)) (δ ρ : Fin m → ℝ) (push : SmoothKnot),
      (∀ i, 0 < δ i) ∧
      (∀ i, 0 < ρ i) ∧
      (∀ i, (ψ i).rOut < 1) ∧
      push.param = standardPushOff param doublePoint ψ δ ε ∧
      (∀ i t, circleBump (ψ i) (doublePoint i).1 t ≠ 0 →
        NearParam (doublePoint i).1 rad t) ∧
      (∀ i t, circleBump (ψ i) (doublePoint i).2 t ≠ 0 →
        NearParam (doublePoint i).2 rad t) ∧
      (∀ i t, circleBump (ψ i) (doublePoint i).1 t = 0 ∨
        circleBump (ψ i) (doublePoint i).2 t = 0) ∧
      (∀ i j t, i ≠ j →
        (circleBump (ψ i) (doublePoint i).1 t = 0 ∨
          circleBump (ψ j) (doublePoint j).1 t = 0) ∧
        (circleBump (ψ i) (doublePoint i).1 t = 0 ∨
          circleBump (ψ j) (doublePoint j).2 t = 0) ∧
        (circleBump (ψ i) (doublePoint i).2 t = 0 ∨
          circleBump (ψ j) (doublePoint j).1 t = 0) ∧
        (circleBump (ψ i) (doublePoint i).2 t = 0 ∨
          circleBump (ψ j) (doublePoint j).2 t = 0)) ∧
      (∀ i, StripEmbedded param (doublePoint i).1 (crossingNormal param (doublePoint i)) rad (δ i)) ∧
      (∀ i, StripEmbedded param (doublePoint i).2 (crossingNormal param (doublePoint i)) rad (δ i)) ∧
      (∀ i j, i ≠ j →
        Disjoint (Metric.ball (param (doublePoint i).1) (ρ i))
          (Metric.ball (param (doublePoint j).1) (ρ j))) ∧
      (∀ i t, param t ∈ Metric.ball (param (doublePoint i).1) (ρ i) →
        NearParam (doublePoint i).1 rad t ∨ NearParam (doublePoint i).2 rad t) ∧
      (∀ t, param t ∉ ballUnion (fun i => param (doublePoint i).1) ρ →
        (resolution ε).param t = param t) ∧
      AmbientIsotopicRel (ballUnion (fun i => param (doublePoint i).1) ρ) (resolution ε) push

/-- View a smooth knot as a singular knot with zero double points. -/
noncomputable def SmoothKnot.toSingularZero (K : SmoothKnot) : SingularKnot 0 where
  param := K.param
  periodic := K.periodic
  smooth := K.smooth
  immersion := K.immersion
  doublePoint := Fin.elim0
  doublePoint_mem := fun i => Fin.elim0 i
  doublePoint_eq := fun i => Fin.elim0 i
  doublePoint_transverse := fun i => Fin.elim0 i
  doublePoint_disjoint := fun i => Fin.elim0 i
  only_doublePoints := by
    intro s t hs hst ht heq
    obtain ⟨k, hk⟩ := K.injective_period s t heq
    have hk_lt : (k : ℝ) < 0 := by linarith
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
    have hk1 : k < 0 := by exact_mod_cast hk_lt
    have hk2 : -1 < k := by exact_mod_cast hk_gt
    omega
  rad := 1 / 4
  rad_pos := by norm_num
  rad_disjoint := fun i => Fin.elim0 i
  resolution := fun _ => K
  resolves_outside := fun _ _ _ => rfl
  resolves_local := fun _ _ i => Fin.elim0 i
  resolves_sign := fun _ i => Fin.elim0 i
  resolves_standard := by
    intro ε
    refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, K, ?_⟩
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i j t hij => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i j hij => Fin.elim0 i, fun i t ht => Fin.elim0 i, ?_, ?_⟩
    · funext t
      simp [standardPushOff]
    · intro t ht
      rfl
    · refine ⟨fun _ => Homeomorph.refl R3, continuous_snd, fun _ => rfl, ?_, ?_⟩
      · intro s x hx
        rfl
      · simp

/-- The alternating resolution sum of a singular knot. -/
noncomputable def vassilievSum {m : ℕ} (S : SingularKnot m) : Knot →₀ ℚ :=
  ∑ ε : Fin m → Bool,
    Finsupp.single (Quotient.mk knotSetoid (S.resolution ε))
      ((-1 : ℚ) ^ (Finset.univ.filter fun i => ε i).card)

/-- Singular knots whose alternating sums generate the Vassiliev filtration, together with the
restriction data needed for the filtration to be decreasing. -/
inductive EnrichedSingular : ℕ → Type
  | zero : SingularKnot 0 → EnrichedSingular 0
  | succ {m : ℕ} : SingularKnot (m + 1) → EnrichedSingular m → EnrichedSingular m →
      EnrichedSingular (m + 1)

/-- The alternating sum attached to an enriched singular knot. -/
noncomputable def enrichedSum : {m : ℕ} → EnrichedSingular m → Knot →₀ ℚ
  | _, .zero S => vassilievSum S
  | _, .succ S _ _ => vassilievSum S

/-- An enriched singular knot is valid when each successor splits as a difference of its restrictions. -/
def EnrichedSingular.valid : {m : ℕ} → EnrichedSingular m → Prop
  | _, .zero _ => True
  | _, .succ S L R =>
      L.valid ∧ R.valid ∧ vassilievSum S = enrichedSum L - enrichedSum R

/-- The Vassiliev filtration: `filtration m` is spanned by alternating sums of singular knots with
`m` double points. -/
noncomputable def vassilievFiltration (m : ℕ) : Submodule ℚ (Knot →₀ ℚ) :=
  Submodule.span ℚ {x | ∃ S : EnrichedSingular m, S.valid ∧ enrichedSum S = x}

/-- The algebraic data of a Vassiliev filtration on oriented knot types. -/
structure SingularKnotFiltration where
  Knot : Type
  [knotDecEq : DecidableEq Knot]
  unknot : Knot
  filtration : ℕ → Submodule ℚ (Knot →₀ ℚ)
  antitone : ∀ m, filtration (m + 1) ≤ filtration m
  /-- Elements of the first filtration term have coefficient sum zero. -/
  aug_filtration_one : ∀ x ∈ filtration 1, x.sum (fun _ q => q) = 0

attribute [instance] SingularKnotFiltration.knotDecEq

/-- The concrete Vassiliev filtration on oriented knot types. -/
noncomputable def knotFiltration : SingularKnotFiltration where
  Knot := Knot
  unknot := Quotient.mk knotSetoid
    { param := unknotParam
      periodic := by
        intro t
        simp [unknotParam, Real.cos_add, Real.sin_add, mul_add, Real.cos_two_pi, Real.sin_two_pi]
      smooth := by
        unfold unknotParam
        refine (PiLp.contDiff_toLp).comp ?_
        refine contDiff_pi.2 ?_
        intro i
        fin_cases i
        · exact Real.contDiff_cos.comp (by fun_prop)
        · exact Real.contDiff_sin.comp (by fun_prop)
        · exact contDiff_const
      immersion := by
        intro t h
        have hcos : HasDerivAt (fun s => Real.cos (2 * Real.pi * s))
            (-(Real.sin (2 * Real.pi * t) * (2 * Real.pi))) t :=
          by simpa [id, mul_one] using ((hasDerivAt_id t).const_mul (2 * Real.pi)).cos
        have hsin : HasDerivAt (fun s => Real.sin (2 * Real.pi * s))
            (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t :=
          by simpa [id, mul_one] using ((hasDerivAt_id t).const_mul (2 * Real.pi)).sin
        have h0 : deriv (fun s => unknotParam s 0) t =
            -(Real.sin (2 * Real.pi * t) * (2 * Real.pi)) := by
          simpa [unknotParam] using hcos.deriv
        have h1 : deriv (fun s => unknotParam s 1) t =
            Real.cos (2 * Real.pi * t) * (2 * Real.pi) := by
          simpa [unknotParam] using hsin.deriv
        have hdiff : DifferentiableAt ℝ unknotParam t := by
          have hsmooth : ContDiff ℝ (⊤ : WithTop ℕ∞) unknotParam := by
            unfold unknotParam
            refine (PiLp.contDiff_toLp).comp ?_
            refine contDiff_pi.2 ?_
            intro i
            fin_cases i
            · exact Real.contDiff_cos.comp (by fun_prop)
            · exact Real.contDiff_sin.comp (by fun_prop)
            · exact contDiff_const
          exact (hsmooth.differentiable (by simp)).differentiableAt
        have hcoord (i : Fin 3) :
            deriv (fun s => unknotParam s i) t = (deriv unknotParam t) i := by
          have hp := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp t hdiff.hasFDerivAt).hasDerivAt
          have hfun : (fun s => unknotParam s i) = EuclideanSpace.proj i ∘ unknotParam := rfl
          rw [hfun, hp.deriv]
          simp [fderiv_eq_smul_deriv]
        have hz0 : deriv (fun s => unknotParam s 0) t = 0 := by
          simpa [h] using hcoord 0
        have hz1 : deriv (fun s => unknotParam s 1) t = 0 := by
          simpa [h] using hcoord 1
        have hpi : (2 * Real.pi) ≠ 0 := by positivity
        have hsin0 : Real.sin (2 * Real.pi * t) = 0 := by
          have : Real.sin (2 * Real.pi * t) * (2 * Real.pi) = 0 := by
            simpa [h0] using hz0
          exact (mul_eq_zero.1 this).resolve_right hpi
        have hcos0 : Real.cos (2 * Real.pi * t) = 0 := by
          have : Real.cos (2 * Real.pi * t) * (2 * Real.pi) = 0 := by
            simpa [h1] using hz1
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
    }
  knotDecEq := Classical.decEq Knot
  filtration := vassilievFiltration
  antitone := by
    intro m
    refine Submodule.span_le.2 ?_
    rintro x ⟨S, hvalid, rfl⟩
    match S, hvalid with
    | .succ S L R, ⟨hL, hR, hsplit⟩ =>
      change vassilievSum S ∈ vassilievFiltration m
      rw [hsplit]
      exact Submodule.sub_mem _
        (Submodule.subset_span ⟨L, hL, rfl⟩)
        (Submodule.subset_span ⟨R, hR, rfl⟩)
  aug_filtration_one := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => Finsupp.sum x (fun _ q => q) = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro y ⟨S, hvalid, rfl⟩
      match S, hvalid with
      | .succ S (.zero L) (.zero R), ⟨_, _, hsplit⟩ =>
        change (vassilievSum S).sum (fun _ q => q) = 0
        rw [hsplit]
        have h0 : ∀ T : SingularKnot 0, (vassilievSum T).sum (fun _ q => q) = 1 := by
          intro T
          simp [vassilievSum, Finsupp.sum_single_index]
        rw [Finsupp.sum_sub_index]
        · simp [enrichedSum, h0]
        · intros; rfl
    · simp
    · intro y z _ _ hy hz
      rw [Finsupp.sum_add_index]
      · simp [hy, hz]
      · intros; rfl
      · intros; rfl
    · intro c y _ hy
      have hsmul : ∀ y : Knot →₀ ℚ, (c • y).sum (fun _ q => q) = c * y.sum (fun _ q => q) := by
        intro y
        induction y using Finsupp.induction with
        | zero => simp
        | single_add a b f _ _ ih =>
          rw [smul_add, Finsupp.sum_add_index, Finsupp.sum_add_index]
          · have hsingle : c • Finsupp.single a b = Finsupp.single a (c * b) := by
              ext x
              by_cases hx : x = a <;> simp [hx]
            rw [hsingle, Finsupp.sum_single_index]
            · simp [ih, mul_add]
            · simp
          all_goals intros; ring
      simp [hsmul y, hy]

/-- Sanity check: the positive and negative resolutions of any $1$-singular knot have distinct
parametrizations. -/
@[category test, AMS 57]
theorem singularKnot_resolutions_ne_param (S : SingularKnot 1) :
    (S.resolution (fun _ => false)).param ≠ (S.resolution (fun _ => true)).param := by
  intro heq
  have hpos := S.resolves_sign (fun _ => false) 0
  have hneg := S.resolves_sign (fun _ => true) 0
  simp only [↓reduceIte, Bool.true_eq_false] at hpos hneg
  rw [heq] at hpos
  linarith

/-- Sanity check: a genuine crossing change (the difference between the positive and negative
resolutions of a $1$-singular knot) lies in the first Vassiliev filtration term. -/
@[category test, AMS 57]
theorem crossing_change_mem_vassilievFiltration_one (S : SingularKnot 1) :
    Finsupp.single (Quotient.mk knotSetoid (S.resolution (fun _ => false))) (1 : ℚ) -
      Finsupp.single (Quotient.mk knotSetoid (S.resolution (fun _ => true))) (1 : ℚ) ∈
        vassilievFiltration 1 := by
  have hsum : vassilievSum S =
      Finsupp.single (Quotient.mk knotSetoid (S.resolution (fun _ => false))) (1 : ℚ) -
        Finsupp.single (Quotient.mk knotSetoid (S.resolution (fun _ => true))) (1 : ℚ) := by
    unfold vassilievSum
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) =
        {fun _ => false, fun _ => true} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hf : f 0
      · left; funext i; fin_cases i; exact hf
      · right; funext i; fin_cases i; exact hf
    have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
      intro h
      have := congrFun h 0
      simp at this
    rw [huniv, Finset.sum_pair hne]
    simp [sub_eq_add_neg]
  have hL : enrichedSum (.zero (S.resolution (fun _ => false)).toSingularZero) =
      Finsupp.single (Quotient.mk knotSetoid (S.resolution (fun _ => false))) (1 : ℚ) := by
    simp [enrichedSum, vassilievSum, SmoothKnot.toSingularZero]
  have hR : enrichedSum (.zero (S.resolution (fun _ => true)).toSingularZero) =
      Finsupp.single (Quotient.mk knotSetoid (S.resolution (fun _ => true))) (1 : ℚ) := by
    simp [enrichedSum, vassilievSum, SmoothKnot.toSingularZero]
  rw [← hsum]
  exact Submodule.subset_span
    ⟨.succ S (.zero (S.resolution (fun _ => false)).toSingularZero)
      (.zero (S.resolution (fun _ => true)).toSingularZero),
      ⟨trivial, trivial, by rw [hsum, hL, hR]⟩, rfl⟩

/-- The linear extension of a knot invariant to the free vector space on knots. -/
noncomputable def invariantExtension (F : SingularKnotFiltration) (v : F.Knot → ℚ) :
    (F.Knot →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ v

/-- A knot invariant has finite type of order at most `m`. -/
def IsFiniteTypeInvariant (F : SingularKnotFiltration) (m : ℕ) (v : F.Knot → ℚ) : Prop :=
  ∀ x ∈ F.filtration (m + 1), invariantExtension F v x = 0

/-- A knot invariant is of finite type. -/
def IsVassilievInvariant (F : SingularKnotFiltration) (v : F.Knot → ℚ) : Prop :=
  ∃ m, IsFiniteTypeInvariant F m v

/-- Finite-type invariants separate knot types. -/
def CompletenessStatement (F : SingularKnotFiltration) : Prop :=
  ∀ K₁ K₂ : F.Knot,
    (∀ v : F.Knot → ℚ, IsVassilievInvariant F v → v K₁ = v K₂) → K₁ = K₂

/-- Finite-type invariants detect the unknot. -/
def UnknotDetectionStatement (F : SingularKnotFiltration) : Prop :=
  ∀ K : F.Knot,
    (∀ v : F.Knot → ℚ, IsVassilievInvariant F v → v K = v F.unknot) → K = F.unknot

/--
**Vassiliev's completeness conjecture.**

Finite-type invariants separate oriented knots in $S^3$.
-/
@[category research open, AMS 57]
theorem vassiliev_completeness_conjecture : CompletenessStatement knotFiltration := by
  sorry

/--
**Vassiliev's unknot detection conjecture.**

If every finite-type invariant takes the same value on a knot and on the unknot, then the knot is
the unknot.
-/
@[category research open, AMS 57]
theorem vassiliev_unknot_detection_conjecture : UnknotDetectionStatement knotFiltration := by
  sorry

/-- An invariant of order at most `m` is also of order at most `m'` whenever `m ≤ m'`. -/
@[category test, AMS 57]
theorem isFiniteTypeInvariant_mono (F : SingularKnotFiltration) {m m' : ℕ} (hm : m ≤ m')
    {v : F.Knot → ℚ} (hv : IsFiniteTypeInvariant F m v) :
    IsFiniteTypeInvariant F m' v := by
  intro x hx
  have hle : F.filtration (m' + 1) ≤ F.filtration (m + 1) := by
    clear hx
    induction hm with
    | refl => exact le_rfl
    | step _ ih => exact (F.antitone _).trans ih
  exact hv x (hle hx)

/-- Every constant knot invariant has finite type of order $0$. -/
@[category test, AMS 57]
theorem isFiniteTypeInvariant_const (F : SingularKnotFiltration) (c : ℚ) :
    IsFiniteTypeInvariant F 0 (fun _ => c) := by
  intro x hx
  have hsum : x.sum (fun _ q => q) = 0 := F.aug_filtration_one x hx
  have : invariantExtension F (fun _ => c) x = x.sum (fun _ q => q) * c := by
    simp [invariantExtension, Finsupp.linearCombination_apply, Finsupp.sum_mul]
  simp [this, hsum]

/-- Finite-type invariants of order at most `m` are closed under addition. -/
@[category test, AMS 57]
theorem isFiniteTypeInvariant_add (F : SingularKnotFiltration) {m : ℕ}
    {v w : F.Knot → ℚ} (hv : IsFiniteTypeInvariant F m v) (hw : IsFiniteTypeInvariant F m w) :
    IsFiniteTypeInvariant F m (v + w) := by
  intro x hx
  have hsum : ∀ x, invariantExtension F (v + w) x =
      invariantExtension F v x + invariantExtension F w x := by
    intro x
    simp [invariantExtension, Finsupp.linearCombination_apply]
    induction x using Finsupp.induction with
    | zero => simp
    | single_add a b f _ _ ih =>
      rw [Finsupp.sum_add_index, Finsupp.sum_add_index, Finsupp.sum_add_index]
      · simp [ih]
        ring
      all_goals intros; simp [add_mul]
  simp [hsum x, hv x hx, hw x hx]

/-- Finite-type invariants of order at most `m` are closed under scalar multiplication. -/
@[category test, AMS 57]
theorem isFiniteTypeInvariant_smul (F : SingularKnotFiltration) {m : ℕ} (c : ℚ)
    {v : F.Knot → ℚ} (hv : IsFiniteTypeInvariant F m v) :
    IsFiniteTypeInvariant F m (c • v) := by
  intro x hx
  have hsum : ∀ x, invariantExtension F (c • v) x = c * invariantExtension F v x := by
    intro x
    simp [invariantExtension, Finsupp.linearCombination_apply]
    induction x using Finsupp.induction with
    | zero => simp
    | single_add a b f _ _ ih =>
      rw [Finsupp.sum_add_index, Finsupp.sum_add_index]
      · simp [ih]
        ring
      all_goals intros; ring
  simp [hsum x, hv x hx]

/-- Completeness implies unknot detection. -/
@[category test, AMS 57]
theorem vassiliev_completeness_implies_unknot_detection (F : SingularKnotFiltration)
    (h : CompletenessStatement F) : UnknotDetectionStatement F := by
  intro K hK
  exact h K F.unknot hK

/-- If the difference of two knots lies in every filtration term, every finite-type invariant
takes the same value on them. -/
@[category test, AMS 57]
theorem same_vassiliev_of_diff_in_all_filtrations (F : SingularKnotFiltration) (K₁ K₂ : F.Knot)
    (hdiff : Finsupp.single K₁ 1 - Finsupp.single K₂ 1 ∈ ⨅ m, F.filtration m)
    {v : F.Knot → ℚ} (hv : IsVassilievInvariant F v) :
    v K₁ = v K₂ := by
  obtain ⟨m, hm⟩ := hv
  have hmem : Finsupp.single K₁ 1 - Finsupp.single K₂ 1 ∈ F.filtration (m + 1) :=
    (Submodule.mem_iInf _).1 hdiff (m + 1)
  have hzero := hm _ hmem
  have hlin : invariantExtension F v (Finsupp.single K₁ 1 - Finsupp.single K₂ 1) =
      v K₁ - v K₂ := by
    simp [invariantExtension]
  linarith

end VassilievCompletenessConjecture
