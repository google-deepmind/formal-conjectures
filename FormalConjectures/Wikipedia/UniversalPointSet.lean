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
# Universal point sets for planar graphs

A *universal point set* of order $n$ is a set $S$ of points in the Euclidean plane such that every
planar graph on $n$ vertices has a straight-line drawing in which all vertices are placed at points
of $S$.

Universal point sets of quadratic size exist: every planar graph on $n$ vertices has a
straight-line drawing on an $O(n) \times O(n)$ grid [FPP88, Sch90], and the smallest known
universal point sets have size $n^2/4 - \Theta(n)$ [BCDE14]. On the other hand, every universal
point set of order $n$ has at least $1.293 n - o(n)$ points [SSS18]. The question whether
universal point sets of subquadratic size exist is open.

By Fáry's theorem, a graph is planar if and only if it has a crossing-free straight-line drawing,
so planarity is defined here via straight-line drawings.

*References:*
- [Wikipedia: Universal point set](https://en.wikipedia.org/wiki/Universal_point_set)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- [FPP88] H. de Fraysseix, J. Pach and R. Pollack, *Small sets supporting Fary embeddings of
  planar graphs*, STOC 1988, 426–433.
- [Sch90] W. Schnyder, *Embedding planar graphs on the grid*, SODA 1990, 138–148.
- [BCDE14] M. J. Bannister, Z. Cheng, W. E. Devanny and D. Eppstein, *Superpatterns and universal
  point sets*, J. Graph Algorithms Appl. 18 (2014), 177–209.
- [SSS18] M. Scheucher, H. Schrezenmaier and R. Steiner, *A note on universal point sets for
  planar graphs*, J. Graph Algorithms Appl. 24 (2020), 247–267.
-/

@[expose] public section

open scoped Convex

namespace UniversalPointSet

@[category API, AMS 5 52]
abbrev Plane := ℝ × ℝ

@[category API, AMS 5 52]
def pt (x y : ℝ) : Plane := (x, y)

/-- A straight-line drawing of `G`: vertices go to distinct points, no vertex lies in the relative
interior of an edge not incident to it, and two edges with no common endpoint are disjoint. -/
@[category API, AMS 5 52]
def IsStraightLineDrawing {V : Type*} (G : SimpleGraph V) (p : V → Plane) : Prop :=
  Function.Injective p ∧
  (∀ ⦃u v : V⦄, G.Adj u v → ∀ w, w ≠ u → w ≠ v →
    p w ∉ openSegment ℝ (p u) (p v)) ∧
  (∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' →
    u ≠ u' → u ≠ v' → v ≠ u' → v ≠ v' →
    Disjoint (segment ℝ (p u) (p v)) (segment ℝ (p u') (p v')))

/-- A graph is planar if it has a straight-line drawing in the plane (Fáry's theorem). -/
@[category API, AMS 5 52]
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ p : V → Plane, IsStraightLineDrawing G p

/-- `S` is a universal point set of order `n` if every planar graph on `n` vertices has a
straight-line drawing with all vertices placed at points of `S`. -/
@[category API, AMS 5 52]
def IsUniversalPointSet (n : ℕ) (S : Finset Plane) : Prop :=
  ∀ G : SimpleGraph (Fin n), IsPlanar G →
    ∃ p : Fin n → Plane, IsStraightLineDrawing G p ∧ ∀ v, p v ∈ S

/-- The size of a smallest universal point set of order `n`. -/
@[category API, AMS 5 52]
noncomputable def universalPointSetSize (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset Plane, S.card = k ∧ IsUniversalPointSet n S}

@[category test, AMS 5 52]
noncomputable def triangle : Finset Plane := {pt 0 0, pt 1 0, pt 0 1}

@[category test, AMS 5 52]
theorem triangle_card : triangle.card = 3 := by
  rw [triangle, Finset.card_insert_of_notMem (by simp [pt]),
    Finset.card_insert_of_notMem (by simp [pt]), Finset.card_singleton]

/-- A point of an open segment is a strict convex combination of the endpoints. -/
@[category API, AMS 5 52]
theorem openSegment_fst_lt {a b w : Plane} (h : w ∈ openSegment ℝ a b) (hab : a.1 < b.1) :
    a.1 < w.1 ∧ w.1 < b.1 := by
  rw [openSegment_eq_image] at h
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := h
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  constructor <;> nlinarith

@[category test, AMS 5 52]
theorem collinear_mid : pt 1 0 ∈ openSegment ℝ (pt 0 0) (pt 2 0) := by
  rw [openSegment_eq_image]
  refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
  simp [pt]


/-- No vertex of the triangle lies on the open segment joining the other two. -/
@[category test, AMS 5 52]
theorem triangle_no_between :
    pt 0 1 ∉ openSegment ℝ (pt 0 0) (pt 1 0) ∧
    pt 1 0 ∉ openSegment ℝ (pt 0 0) (pt 0 1) ∧
    pt 0 0 ∉ openSegment ℝ (pt 1 0) (pt 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [openSegment_eq_image] at h
    obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ := h
    have := congrArg Prod.snd hθ
    simp [pt] at this
  · intro h
    rw [openSegment_eq_image] at h
    obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ := h
    have := congrArg Prod.fst hθ
    simp [pt] at this
  · intro h
    rw [openSegment_eq_image] at h
    obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ := h
    have hx := congrArg Prod.fst hθ
    have hy := congrArg Prod.snd hθ
    simp [pt] at hx hy
    linarith

@[category test, AMS 5 52]
def triPos : Fin 3 → Plane := ![pt 0 0, pt 1 0, pt 0 1]

@[category test, AMS 5 52]
theorem triPos_injective : Function.Injective triPos := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [triPos, pt]

@[category test, AMS 5 52]
theorem triPos_mem (v : Fin 3) : triPos v ∈ triangle := by
  fin_cases v <;> simp [triPos, triangle]

/-- Any placement of three points at the triangle vertices is a straight-line drawing of any
graph on three vertices. -/
@[category test, AMS 5 52]
theorem triPos_drawing (G : SimpleGraph (Fin 3)) : IsStraightLineDrawing G triPos := by
  refine ⟨triPos_injective, ?_, ?_⟩
  · intro u v huv w hwu hwv
    obtain ⟨h1, h2, h3⟩ := triangle_no_between
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [triPos] <;>
      (rwa [openSegment_symm])
  · intro u v u' v' h1 h2 a b c d
    exfalso
    have huv := h1.ne
    have huv' := h2.ne
    revert a b c d huv huv'
    fin_cases u <;> fin_cases v <;> fin_cases u' <;> fin_cases v' <;> decide

@[category test, AMS 5 52]
theorem triangle_universal : IsUniversalPointSet 3 triangle := by
  intro G _
  exact ⟨triPos, triPos_drawing G, triPos_mem⟩



/-- The empty graph on `n` vertices is planar. -/
@[category test, AMS 5 52]
theorem isPlanar_bot (n : ℕ) : IsPlanar (⊥ : SimpleGraph (Fin n)) := by
  refine ⟨fun v => (((v : ℕ) : ℝ), (0 : ℝ)), ?_, ?_, ?_⟩
  · intro a b h
    have h' : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := congrArg Prod.fst h
    exact Fin.ext (by exact_mod_cast h')
  · intro u v huv
    simp at huv
  · intro u v u' v' huv
    simp at huv

/-- Every universal point set of order `n` has at least `n` points. -/
@[category test, AMS 5 52]
theorem card_ge_of_isUniversalPointSet {n : ℕ} {S : Finset Plane} (h : IsUniversalPointSet n S) :
    n ≤ S.card := by
  obtain ⟨p, hp, hS⟩ := h ⊥ (isPlanar_bot n)
  have : (Finset.univ.image p).card = n := by
    rw [Finset.card_image_of_injective _ hp.1, Finset.card_univ, Fintype.card_fin]
  rw [← this]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨v, rfl⟩ := hx
  exact hS v


@[category test, AMS 5 52]
theorem universalPointSetSize_three : universalPointSetSize 3 = 3 := by
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨triangle, triangle_card, triangle_universal⟩
  · apply le_csInf
    · exact ⟨3, triangle, triangle_card, triangle_universal⟩
    · rintro k ⟨S, rfl, hS⟩
      exact card_ge_of_isUniversalPointSet hS


/--
**Universal point sets of subquadratic size.** Do there exist universal point sets of
subquadratic size for planar graphs? That is, is the size of the smallest universal point set of
order $n$ equal to $o(n^2)$?
-/
@[category research open, question, AMS 5 52]
theorem universal_point_sets_subquadratic :
    (fun n : ℕ => (universalPointSetSize n : ℝ)) =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

/--
The size of the smallest universal point set of order $n$ is $O(n^2)$: grids of quadratic size
are universal [FPP88].
-/
@[category research solved, AMS 5 52]
theorem universalPointSetSize_isBigO_sq :
    (fun n : ℕ => (universalPointSetSize n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

end UniversalPointSet
