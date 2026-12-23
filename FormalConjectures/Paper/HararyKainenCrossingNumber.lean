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
# The Harary–Kainen–Schwenk crossing-number conjecture

Harary, Kainen and Schwenk conjectured that the crossing number of the Cartesian product of two
cycles is $\operatorname{cr}(C_m \square C_n) = (m-2)n$ for $3 \le m \le n$. The formula $m(n-2)$
agrees with $(m-2)n$ only when $m = n$. The conjecture is known for $m \le 7$ and for
$n \ge m(m+1)$. The ordinary crossing number remains open in the remaining range.

*References:*
* [HKS73] Harary, F., Kainen, P. C. and Schwenk, A. J. (1973). "Toroidal graphs with arbitrarily
  high crossing numbers." *Nanta Math.* 6, pp. 58--67.
* [GS04] Glebsky, L. Y. and Salazar, G. (2004). "The crossing number of $C_m \times C_n$ is as
  conjectured for $n \ge m(m+1)$." *J. Graph Theory* 47, pp. 53--72.
* [West](https://www.dwest.web.illinois.edu/openp/index.html), crossing number of $C_m \square C_n$
-/

@[expose] public section

noncomputable section

open SimpleGraph

namespace HararyKainenCrossingNumber

/-- The Euclidean plane. -/
abbrev Plane := ℝ × ℝ

variable {V : Type*} {G : SimpleGraph V}

/-- A drawing of `G` in the plane. Distinct vertices occupy distinct points. Each edge is an
injective continuous curve between its endpoints, and the interior of the curve meets no vertex. -/
structure Drawing (G : SimpleGraph V) where
  pos : V → Plane
  pos_injective : Function.Injective pos
  curve : G.edgeSet → unitInterval → Plane
  curve_continuous : ∀ e, Continuous (curve e)
  curve_injective : ∀ e, Function.Injective (curve e)
  curve_ends : ∀ e : G.edgeSet, s(curve e 0, curve e 1) = e.1.map pos
  interior_avoids_vertices : ∀ e, ∀ t ∈ Set.Ioo (0 : unitInterval) 1, ∀ v, curve e t ≠ pos v

/-- The drawn edge without its endpoints. -/
def edgeInterior {D : Drawing G} (e : G.edgeSet) : Set Plane :=
  D.curve e '' Set.Ioo (0 : unitInterval) 1

/-- Two edge interiors cross transversally at `point` when a local chart carries them to the
coordinate axes. -/
structure ProperCrossing (first second : Set Plane) (point : Plane) : Prop where
  chart_exists : ∃ chart : OpenPartialHomeomorph Plane Plane,
    point ∈ chart.source ∧ chart point = (0, 0) ∧
    chart '' (chart.source ∩ first) = chart.target ∩ {image | image.2 = 0} ∧
    chart '' (chart.source ∩ second) = chart.target ∩ {image | image.1 = 0}

/-- The points at which two distinct edges meet in their interiors. -/
def crossingPoints (D : Drawing G) : Set Plane :=
  {point | ∃ e f : G.edgeSet, e ≠ f ∧ point ∈ edgeInterior (D := D) e ∧
    point ∈ edgeInterior (D := D) f}

/-- A drawing with finitely many crossing points, each a transversal crossing of exactly two
edges. -/
structure AdmissibleDrawing (G : SimpleGraph V) extends Drawing G where
  crossings_finite : (crossingPoints toDrawing).Finite
  crossings_proper : ∀ e f : G.edgeSet, e ≠ f → ∀ point,
    point ∈ edgeInterior (D := toDrawing) e → point ∈ edgeInterior (D := toDrawing) f →
    ProperCrossing (edgeInterior (D := toDrawing) e) (edgeInterior (D := toDrawing) f) point
  no_triples : ∀ e f g : G.edgeSet, e ≠ f → e ≠ g → f ≠ g →
    edgeInterior (D := toDrawing) e ∩ edgeInterior (D := toDrawing) f ∩
      edgeInterior (D := toDrawing) g = ∅

/-- The number of crossing points of an admissible drawing. -/
def crossingCount (D : AdmissibleDrawing G) : ℕ :=
  D.crossings_finite.toFinset.card

/-- The ordinary crossing number, the least number of crossings in an admissible drawing. -/
def crossingNumber (G : SimpleGraph V) : ℕ :=
  sInf (Set.range (@crossingCount V G))

@[category API, AMS 5]
lemma crossingNumber_le_crossingCount (D : AdmissibleDrawing G) :
    crossingNumber G ≤ crossingCount D :=
  Nat.sInf_le ⟨D, rfl⟩

/-- The straight segment from `a` to `b`. -/
def segmentCurve (a b : Plane) : unitInterval → Plane :=
  Path.segment a b

@[category API, AMS 5]
lemma image_segment_Ioo (a b : Plane) :
    segmentCurve a b '' Set.Ioo (0 : unitInterval) 1 = openSegment ℝ a b := by
  rw [openSegment_eq_image_lineMap]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ⟨ht.1, ht.2⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht.1.le, ht.2.le⟩, ⟨ht.1, ht.2⟩, rfl⟩

/-- The Cartesian product $C_m \square C_n$ has $mn$ vertices. -/
@[category API, AMS 5]
theorem card_cycleProduct (m n : ℕ) :
    Fintype.card (Fin m × Fin n) = m * n := by
  simp

/-- The two writings of the conjectured value agree on the diagonal. -/
@[category API, AMS 5]
theorem harary_formula_eq_of_eq (m : ℕ) : (m - 2) * m = m * (m - 2) :=
  Nat.mul_comm _ _

/-- The cycle $C_3$ is the complete graph on three vertices. -/
@[category API, AMS 5]
theorem cycleGraph_three_eq_top : cycleGraph 3 = (⊤ : SimpleGraph (Fin 3)) := by
  ext u v
  revert u v
  decide

/-- The positions $(0,0)$, $(1,0)$ and $(0,1)$ of a triangle. -/
def triPos : Fin 3 → Plane := ![(0, 0), (1, 0), (0, 1)]

@[category API, AMS 5]
lemma triPos_injective : Function.Injective triPos := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [triPos]

@[category API, AMS 5]
lemma triPos_ne_of_ne {a b : Fin 3} (h : a ≠ b) : triPos a ≠ triPos b :=
  fun hab => h (triPos_injective hab)

@[category API, AMS 5]
lemma not_mem_openSegment_triPos {a b v : Fin 3} (hab : a ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    triPos v ∉ openSegment ℝ (triPos a) (triPos b) := by
  rintro ⟨α, β, hα, hβ, hαβ, hx⟩
  have hx1 := congrArg Prod.fst hx
  have hx2 := congrArg Prod.snd hx
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx1 hx2
  fin_cases v <;> fin_cases a <;> fin_cases b <;>
    simp [triPos] at hx1 hx2 hab hva hvb <;> linarith

@[category API, AMS 5]
lemma tri_key : ∀ a b c d : Fin 3, a ≠ b → c ≠ d → s(a, b) ≠ s(c, d) →
    ∀ x : Plane, x ∈ openSegment ℝ (triPos a) (triPos b) →
    x ∈ openSegment ℝ (triPos c) (triPos d) → False := by
  intro a b c d hab hcd hne x ⟨α, β, hα, hβ, hαβ, hx⟩ ⟨γ, δ, hγ, hδ, hγδ, hy⟩
  have hx1 := congrArg Prod.fst hx
  have hx2 := congrArg Prod.snd hx
  have hy1 := congrArg Prod.fst hy
  have hy2 := congrArg Prod.snd hy
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx1 hx2 hy1 hy2
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [triPos] at hx1 hx2 hy1 hy2 hab hcd hne <;>
    linarith

/-- The straight-line drawing of $C_3$. -/
def triDrawing : Drawing (cycleGraph 3) where
  pos := triPos
  pos_injective := triPos_injective
  curve e := segmentCurve (triPos (Quot.out e.1).1) (triPos (Quot.out e.1).2)
  curve_continuous _ := (Path.segment _ _).continuous
  curve_injective e := by
    have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
    have hne : (Quot.out e.1).1 ≠ (Quot.out e.1).2 := by
      have := (cycleGraph 3).not_isDiag_of_mem_edgeSet e.2
      rwa [← hout, Sym2.mk_isDiag_iff] at this
    intro t₁ t₂ h
    exact Subtype.ext (AffineMap.lineMap_injective ℝ (triPos_ne_of_ne hne) h)
  curve_ends e := by
    have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
    have h0 : segmentCurve (triPos (Quot.out e.1).1) (triPos (Quot.out e.1).2) 0 =
        triPos (Quot.out e.1).1 := Path.source _
    have h1 : segmentCurve (triPos (Quot.out e.1).1) (triPos (Quot.out e.1).2) 1 =
        triPos (Quot.out e.1).2 := Path.target _
    show s(segmentCurve (triPos (Quot.out e.1).1) (triPos (Quot.out e.1).2) 0,
      segmentCurve (triPos (Quot.out e.1).1) (triPos (Quot.out e.1).2) 1) =
        Sym2.map triPos e.1
    rw [h0, h1]
    conv_rhs => rw [← hout]
    rw [Sym2.map_mk]
  interior_avoids_vertices e t ht v h := by
    have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
    have hmem : triPos v ∈ openSegment ℝ (triPos (Quot.out e.1).1) (triPos (Quot.out e.1).2) := by
      rw [← h, ← image_segment_Ioo]
      exact ⟨t, ht, rfl⟩
    have hne : (Quot.out e.1).1 ≠ (Quot.out e.1).2 := by
      have := (cycleGraph 3).not_isDiag_of_mem_edgeSet e.2
      rwa [← hout, Sym2.mk_isDiag_iff] at this
    by_cases hv : v = (Quot.out e.1).1 ∨ v = (Quot.out e.1).2
    · rcases hv with hv | hv
      · rw [hv] at hmem
        exact hne (triPos_injective (left_mem_openSegment_iff.mp hmem))
      · rw [hv, openSegment_symm] at hmem
        exact hne (triPos_injective (left_mem_openSegment_iff.mp hmem)).symm
    · push Not at hv
      exact not_mem_openSegment_triPos hne hv.1 hv.2 hmem

@[category API, AMS 5]
lemma triDrawing_edgeInterior (e : (cycleGraph 3).edgeSet) :
    edgeInterior (D := triDrawing) e =
      openSegment ℝ (triPos (Quot.out e.1).1) (triPos (Quot.out e.1).2) :=
  image_segment_Ioo _ _

@[category API, AMS 5]
lemma tri_crossingPoints_empty : crossingPoints triDrawing = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro p ⟨e, f, hef, he, hf⟩
  rw [triDrawing_edgeInterior] at he hf
  refine tri_key _ _ _ _ ?_ ?_ ?_ p he hf
  · have := (cycleGraph 3).not_isDiag_of_mem_edgeSet e.2
    rwa [← Quot.out_eq e.1, Sym2.mk_isDiag_iff] at this
  · have := (cycleGraph 3).not_isDiag_of_mem_edgeSet f.2
    rwa [← Quot.out_eq f.1, Sym2.mk_isDiag_iff] at this
  · intro h
    refine hef (Subtype.ext ?_)
    calc e.1 = s((Quot.out e.1).1, (Quot.out e.1).2) := (Quot.out_eq e.1).symm
      _ = s((Quot.out f.1).1, (Quot.out f.1).2) := h
      _ = f.1 := Quot.out_eq f.1

/-- The triangle drawing is admissible and has no crossings. -/
def triAdmissible : AdmissibleDrawing (cycleGraph 3) where
  toDrawing := triDrawing
  crossings_finite := by rw [tri_crossingPoints_empty]; exact Set.finite_empty
  crossings_proper := by
    intro e f hef point he hf
    have : point ∈ crossingPoints triDrawing := ⟨e, f, hef, he, hf⟩
    rw [tri_crossingPoints_empty] at this
    exact this.elim
  no_triples := by
    intro e f g hef _ _
    rw [Set.eq_empty_iff_forall_notMem]
    rintro p ⟨⟨hp1, hp2⟩, -⟩
    have : p ∈ crossingPoints triDrawing := ⟨e, f, hef, hp1, hp2⟩
    rw [tri_crossingPoints_empty] at this
    exact this.elim

/-- The cycle $C_3$ has crossing number $0$. -/
@[category API, AMS 5]
theorem crossingNumber_cycleGraph_three : crossingNumber (cycleGraph 3) = 0 := by
  have hcount : crossingCount triAdmissible = 0 := by
    simp only [crossingCount]
    simp [show crossingPoints triAdmissible.toDrawing = ∅ from tri_crossingPoints_empty]
  exact Nat.le_zero.mp (hcount ▸ crossingNumber_le_crossingCount triAdmissible)

/-- The least number of crossings of an admissible drawing of $C_3$ is $0$. -/
@[category API, AMS 5]
theorem isLeast_crossingCount_cycleGraph_three :
    IsLeast (Set.range (@crossingCount (Fin 3) (cycleGraph 3))) 0 := by
  refine ⟨⟨triAdmissible, ?_⟩, ?_⟩
  · simp only [crossingCount]
    simp [show crossingPoints triAdmissible.toDrawing = ∅ from tri_crossingPoints_empty]
  · intro n ⟨D, hD⟩
    exact Nat.zero_le _

/--
The Harary–Kainen–Schwenk conjecture: for $3 \le m \le n$, the least number of crossings in an
admissible drawing of $C_m \square C_n$ is $(m-2)n$.
-/
@[category research open, AMS 5]
theorem harary_kainen_schwenk (m n : ℕ) (hm : 3 ≤ m) (hn : m ≤ n) :
    IsLeast (Set.range (@crossingCount (Fin m × Fin n) (cycleGraph m □ cycleGraph n)))
      ((m - 2) * n) := by
  sorry

end HararyKainenCrossingNumber
