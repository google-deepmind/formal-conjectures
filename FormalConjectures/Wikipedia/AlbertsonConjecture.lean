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
# Albertson's conjecture

The *crossing number* $\operatorname{cr}(G)$ of a graph $G$ is the least number of crossings in a
drawing of $G$ in the plane.

**Albertson's conjecture** (Albertson, 2007) says that among all graphs with chromatic number $n$,
the complete graph $K_n$ has the smallest crossing number: if $\chi(G) \ge n$, then
$\operatorname{cr}(G) \ge \operatorname{cr}(K_n)$.

The conjecture holds for $n \le 18$. The case $n = 5$ is equivalent to the four colour theorem.

*References:*
- [Wikipedia: Albertson conjecture](https://en.wikipedia.org/wiki/Albertson_conjecture)
- [Wikipedia: Crossing number (graph theory)](https://en.wikipedia.org/wiki/Crossing_number_(graph_theory))
- [ACF09] M. O. Albertson, D. W. Cranston and J. Fox, *Crossings, colorings, and cliques*,
  Electron. J. Combin. 16 (2009), R45.
-/

@[expose] public section

noncomputable section

open SimpleGraph

namespace AlbertsonConjecture

/-- The Euclidean plane. -/
@[category API, AMS 5]
abbrev Plane := ℝ × ℝ

variable {V : Type*} {G : SimpleGraph V}

/-- A drawing of `G` in the plane: distinct vertices are placed at distinct points, and each edge
is drawn as an injective continuous curve whose endpoints are its two vertices and whose interior
avoids every vertex. -/
@[category API, AMS 5]
structure Drawing (G : SimpleGraph V) where
  /-- The position of a vertex. -/
  pos : V → Plane
  pos_injective : Function.Injective pos
  /-- The curve drawing an edge, parametrised by the unit interval. -/
  curve : G.edgeSet → unitInterval → Plane
  curve_continuous : ∀ e, Continuous (curve e)
  curve_injective : ∀ e, Function.Injective (curve e)
  /-- The endpoints of the curve of an edge are the positions of its two vertices. -/
  curve_ends : ∀ e : G.edgeSet, s(curve e 0, curve e 1) = e.1.map pos
  interior_avoids_vertices : ∀ e, ∀ t ∈ Set.Ioo (0 : unitInterval) 1, ∀ v, curve e t ≠ pos v

/-- The drawn edge without its endpoints. -/
@[category API, AMS 5]
def edgeInterior {D : Drawing G} (e : G.edgeSet) : Set Plane :=
  D.curve e '' Set.Ioo (0 : unitInterval) 1

/-- `first` and `second` cross transversally at `point`: near `point` a homeomorphic chart
carries them to the two coordinate axes. -/
@[category API, AMS 5]
structure ProperCrossing (first second : Set Plane) (point : Plane) : Prop where
  chart_exists : ∃ chart : OpenPartialHomeomorph Plane Plane,
    point ∈ chart.source ∧ chart point = (0, 0) ∧
    chart '' (chart.source ∩ first) = chart.target ∩ {image | image.2 = 0} ∧
    chart '' (chart.source ∩ second) = chart.target ∩ {image | image.1 = 0}

/-- The points where two distinct edges meet. -/
@[category API, AMS 5]
def crossingPoints (D : Drawing G) : Set Plane :=
  {point | ∃ e f : G.edgeSet, e ≠ f ∧ point ∈ edgeInterior (D := D) e ∧
    point ∈ edgeInterior (D := D) f}

/-- A drawing with finitely many crossing points, each a transversal crossing of exactly two
edges. -/
@[category API, AMS 5]
structure AdmissibleDrawing (G : SimpleGraph V) extends Drawing G where
  crossings_finite : (crossingPoints toDrawing).Finite
  crossings_proper : ∀ e f : G.edgeSet, e ≠ f → ∀ point,
    point ∈ edgeInterior (D := toDrawing) e → point ∈ edgeInterior (D := toDrawing) f →
    ProperCrossing (edgeInterior (D := toDrawing) e) (edgeInterior (D := toDrawing) f) point
  no_triples : ∀ e f g : G.edgeSet, e ≠ f → e ≠ g → f ≠ g →
    edgeInterior (D := toDrawing) e ∩ edgeInterior (D := toDrawing) f ∩
      edgeInterior (D := toDrawing) g = ∅

/-- The number of crossing points of an admissible drawing. -/
@[category API, AMS 5]
def crossingCount (D : AdmissibleDrawing G) : ℕ :=
  D.crossings_finite.toFinset.card

/-- The crossing number `cr(G)` of `G`: the least number of crossing points of an admissible
drawing of `G`. -/
@[category API, AMS 5]
def crossingNumber (G : SimpleGraph V) : ℕ :=
  sInf (Set.range (@crossingCount V G))

/-- The interior of the straight segment from `a` to `b` is the open segment between them. -/
@[category API, AMS 5]
theorem image_segment_Ioo (a b : Plane) :
    Path.segment a b '' Set.Ioo (0 : unitInterval) 1 = openSegment ℝ a b := by
  rw [openSegment_eq_image_lineMap]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ⟨ht.1, ht.2⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht.1.le, ht.2.le⟩, ⟨ht.1, ht.2⟩, rfl⟩

/-- The straight-line drawing of `G` given by an injective placement `pos` of the vertices such that
no vertex lies in the interior of an edge that is not incident to it. -/
@[category API, AMS 5]
def straightDrawing (pos : V → Plane) (hpos : Function.Injective pos)
    (havoid : ∀ e : G.edgeSet, ∀ v, pos v ∉ e.1.map pos →
      ∀ a b, e.1 = s(a, b) → pos v ∉ openSegment ℝ (pos a) (pos b)) : Drawing G where
  pos := pos
  pos_injective := hpos
  curve e := Path.segment (pos (Quot.out e.1).1) (pos (Quot.out e.1).2)
  curve_continuous e := (Path.segment _ _).continuous
  curve_injective e := by
    have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
    have hne : (Quot.out e.1).1 ≠ (Quot.out e.1).2 := by
      have := G.not_isDiag_of_mem_edgeSet e.2
      rw [← hout, Sym2.mk_isDiag_iff] at this
      exact this
    intro t₁ t₂ h
    exact Subtype.ext (AffineMap.lineMap_injective ℝ (fun hh => hne (hpos hh)) h)
  curve_ends e := by
    have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
    have h0 : Path.segment (pos (Quot.out e.1).1) (pos (Quot.out e.1).2) 0 =
        pos (Quot.out e.1).1 := Path.source _
    have h1 : Path.segment (pos (Quot.out e.1).1) (pos (Quot.out e.1).2) 1 =
        pos (Quot.out e.1).2 := Path.target _
    show s(Path.segment (pos (Quot.out e.1).1) (pos (Quot.out e.1).2) 0,
      Path.segment (pos (Quot.out e.1).1) (pos (Quot.out e.1).2) 1) = Sym2.map pos e.1
    rw [h0, h1]
    conv_rhs => rw [← hout]
    rw [Sym2.map_mk]
  interior_avoids_vertices e t ht v h := by
    have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
    have hmem : pos v ∈ openSegment ℝ (pos (Quot.out e.1).1) (pos (Quot.out e.1).2) := by
      rw [← h, ← image_segment_Ioo]
      exact ⟨t, ht, rfl⟩
    by_cases hv : pos v ∈ e.1.map pos
    · rw [← hout, Sym2.map_mk, Sym2.mem_iff] at hv
      rcases hv with hv | hv
      · rw [hv, openSegment_symm] at hmem
        exact (fun hh => (G.not_isDiag_of_mem_edgeSet e.2) (by rw [← hout, Sym2.mk_isDiag_iff]; exact (hpos hh).symm)) (right_mem_openSegment_iff.mp hmem)
      · rw [hv] at hmem
        exact (fun hh => (G.not_isDiag_of_mem_edgeSet e.2) (by rw [← hout, Sym2.mk_isDiag_iff]; exact hpos hh)) (right_mem_openSegment_iff.mp hmem)
    · exact havoid e v hv _ _ hout.symm hmem

@[category test, AMS 5]
theorem out_eq (e : G.edgeSet) : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1

/-- The positions $(0,0)$, $(1,0)$, $(0,1)$ of the vertices of a triangle. -/
@[category API, AMS 5]
def triPos : Fin 3 → Plane := ![(0, 0), (1, 0), (0, 1)]

@[category test, AMS 5]
theorem triPos_injective : Function.Injective triPos := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [triPos]

@[category test, AMS 5]
theorem tri_avoid (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) (v : Fin 3) :
    ∀ a b, e.1 = s(a, b) → v ≠ a → v ≠ b →
      triPos v ∉ openSegment ℝ (triPos a) (triPos b) := by
  intro a b he hva hvb
  have hab : a ≠ b := by
    have := (⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet e.2
    rw [he, Sym2.mk_isDiag_iff] at this
    exact this
  rintro ⟨α, β, hα, hβ, hαβ, hx⟩
  have hx1 := congrArg Prod.fst hx
  have hx2 := congrArg Prod.snd hx
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx1 hx2
  fin_cases v <;> fin_cases a <;> fin_cases b <;>
    simp [triPos] at hx1 hx2 hab hva hvb <;> linarith

/-- Two distinct edges of the triangle have disjoint open segments between their `triPos` points. -/
@[category test, AMS 5]
theorem tri_key : ∀ a b c d : Fin 3, a ≠ b → c ≠ d → s(a, b) ≠ s(c, d) →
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
    try linarith

/-- The straight-line drawing of the triangle with vertices at $(0,0)$, $(1,0)$ and $(0,1)$. -/
@[category API, AMS 5]
def triDrawing : Drawing (⊤ : SimpleGraph (Fin 3)) :=
  straightDrawing triPos triPos_injective (fun e v hv a b he => by
    refine tri_avoid e v a b he ?_ ?_
    · rintro rfl; exact hv (by rw [he, Sym2.map_mk]; exact Sym2.mem_mk_left _ _)
    · rintro rfl; exact hv (by rw [he, Sym2.map_mk]; exact Sym2.mem_mk_right _ _))

@[category test, AMS 5]
theorem triDrawing_edgeInterior (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    edgeInterior (D := triDrawing) e =
      openSegment ℝ (triPos (Quot.out e.1).1) (triPos (Quot.out e.1).2) :=
  image_segment_Ioo _ _

@[category test, AMS 5]
theorem tri_crossingPoints_empty : crossingPoints triDrawing = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro p ⟨e, f, hef, he, hf⟩
  rw [triDrawing_edgeInterior] at he hf
  have hout_e := out_eq e
  have hout_f := out_eq f
  refine tri_key _ _ _ _ ?_ ?_ ?_ p he hf
  · have := (⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet e.2
    rwa [← hout_e, Sym2.mk_isDiag_iff] at this
  · have := (⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet f.2
    rwa [← hout_f, Sym2.mk_isDiag_iff] at this
  · rw [hout_e, hout_f]
    exact fun h => hef (Subtype.ext h)

/-- The straight-line drawing of the triangle is admissible and has no crossings. -/
@[category API, AMS 5]
def triAdmissible : AdmissibleDrawing (⊤ : SimpleGraph (Fin 3)) where
  toDrawing := triDrawing
  crossings_finite := by rw [tri_crossingPoints_empty]; exact Set.finite_empty
  crossings_proper := by
    intro e f hef point he hf
    exfalso
    have : point ∈ crossingPoints triDrawing := ⟨e, f, hef, he, hf⟩
    rw [tri_crossingPoints_empty] at this
    exact this
  no_triples := by
    intro e f g hef _ _
    rw [Set.eq_empty_iff_forall_notMem]
    rintro p ⟨⟨hp1, hp2⟩, -⟩
    have : p ∈ crossingPoints triDrawing := ⟨e, f, hef, hp1, hp2⟩
    rw [tri_crossingPoints_empty] at this
    exact this

@[category test, AMS 5]
theorem crossingCount_triAdmissible : crossingCount triAdmissible = 0 := by
  simp only [crossingCount]
  have h : crossingPoints triAdmissible.toDrawing = ∅ := tri_crossingPoints_empty
  simp [h]

/-- The triangle $K_3$ can be drawn with no crossings, so its crossing number is $0$. -/
@[category test, AMS 5]
theorem crossingNumber_top_fin_three : crossingNumber (⊤ : SimpleGraph (Fin 3)) = 0 :=
  Nat.le_zero.mp (crossingCount_triAdmissible ▸ Nat.sInf_le ⟨triAdmissible, rfl⟩)

/-- The complete graph $K_n$. -/
@[category API, AMS 5]
abbrev complete (n : ℕ) : SimpleGraph (Fin n) := ⊤

/--
**Albertson's conjecture** (Albertson, 2007).

Among all graphs with chromatic number at least $n$, the complete graph $K_n$ has the smallest
crossing number: if $n \le \chi(G)$, then $\operatorname{cr}(K_n) \le \operatorname{cr}(G)$.
-/
@[category research open, AMS 5]
theorem albertson_conjecture (n : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : (n : ℕ∞) ≤ G.chromaticNumber) :
    crossingNumber (complete n) ≤ crossingNumber G := by
  sorry

/-- The complete graph $K_n$ has chromatic number $n$. -/
@[category test, AMS 5]
theorem chromaticNumber_complete (n : ℕ) : (complete n).chromaticNumber = n := by
  simp [complete]

/-- The triangle $K_3$ has crossing number $0$: it is planar. -/
@[category test, AMS 5]
theorem crossingNumber_complete_three : crossingNumber (complete 3) = 0 :=
  crossingNumber_top_fin_three

/-- The case $n = 3$ of Albertson's conjecture holds, since $\operatorname{cr}(K_3) = 0$. -/
@[category test, AMS 5]
theorem albertson_three {V : Type} [Fintype V] (G : SimpleGraph V)
    (_h : (3 : ℕ∞) ≤ G.chromaticNumber) :
    crossingNumber (complete 3) ≤ crossingNumber G := by
  rw [crossingNumber_complete_three]
  exact Nat.zero_le _

end AlbertsonConjecture

end
