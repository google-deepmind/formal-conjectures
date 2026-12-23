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

/-- A singular knot with `m` double points, together with its $2^m$ resolutions. -/
structure SingularKnot (m : ℕ) where
  param : ℝ → R3
  periodic : Function.Periodic param 1
  smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) param
  /-- Parameter pairs of the double points. -/
  doublePoint : Fin m → ℝ × ℝ
  resolution : (Fin m → Bool) → SmoothKnot
  /-- Away from the double points, every resolution follows the singular knot. -/
  resolves : ∀ ε t, (∀ i, t ≠ (doublePoint i).1 ∧ t ≠ (doublePoint i).2) →
    (resolution ε).param t = param t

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
