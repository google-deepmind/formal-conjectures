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
# Conway's thrackle conjecture

*References:*
- [Wikipedia: Thrackle](https://en.wikipedia.org/wiki/Thrackle)
- D. R. Woodall, *Thrackles and deadlock*, in *Combinatorial Mathematics and its Applications*
  (ed. D. J. A. Welsh), Academic Press, 1971, 335–347.
- L. Lovász, J. Pach, M. Szegedy, *On Conway's thrackle conjecture*, Discrete Comput. Geom. 18
  (1997), 369–376.

A *thrackle* is a drawing of a graph in the plane in which every pair of edges meets exactly once,
either at a common endpoint or at a proper crossing. Conway conjectured that a thrackle has at
most as many edges as vertices.

Every cycle other than the $4$-cycle can be drawn as a thrackle, so the bound would be sharp. The
conjecture is known for linear thrackles (edges drawn as straight segments) and for $x$-monotone
drawings, and every thrackle on $n$ vertices is known to have $O(n)$ edges, but the conjecture is
open in general.

In this file edges are drawn as *polygonal arcs* (polygonal chains), the piecewise linear form of
Jordan arcs.
-/

@[expose] public section

open Set EuclideanGeometry

namespace ThrackleConjecture

/-- The point set traced by the polygonal chain through the points of a list. -/
def chainSet : List ℝ² → Set ℝ²
  | [] => ∅
  | [a] => {a}
  | a :: b :: l => segment ℝ a b ∪ chainSet (b :: l)

/-- The ordered pairs of consecutive points of a list, i.e. the segments of the chain. -/
def chainSegs : List ℝ² → List (ℝ² × ℝ²)
  | a :: b :: l => (a, b) :: chainSegs (b :: l)
  | _ => []

/-- A list of points describes a *polygonal arc* from `a` to `b` if it starts at `a`, ends at `b`,
has at least one segment, consecutive points are distinct, and the chain does not meet itself
except at shared endpoints of consecutive segments. -/
def IsPolygonalArc (l : List ℝ²) (a b : ℝ²) : Prop :=
  l.head? = some a ∧ l.getLast? = some b ∧ 2 ≤ l.length ∧
  (∀ s ∈ chainSegs l, s.1 ≠ s.2) ∧
  l.Nodup ∧
  (∀ s ∈ chainSegs l, ∀ t ∈ chainSegs l, s ≠ t →
    segment ℝ s.1 s.2 ∩ segment ℝ t.1 t.2 ⊆
      ({s.1, s.2} : Set ℝ²) ∩ ({t.1, t.2} : Set ℝ²)) ∧
  (∀ s ∈ chainSegs l, ∀ x ∈ l, x ∉ segment ℝ s.1 s.2 ∨ x = s.1 ∨ x = s.2)

/-- A drawing of a graph `G` by polygonal arcs: vertices are placed injectively in the plane and
every edge is assigned a polygonal arc joining its endpoints. -/
structure ArcDrawing {V : Type*} (G : SimpleGraph V) where
  /-- The position of each vertex. -/
  pos : V → ℝ²
  /-- The polygonal chain drawn for each pair of vertices. -/
  arc : V → V → List ℝ²
  pos_injective : Function.Injective pos
  arc_symm : ∀ u v, arc v u = (arc u v).reverse
  isArc : ∀ ⦃u v⦄, G.Adj u v → IsPolygonalArc (arc u v) (pos u) (pos v)

variable {V : Type*} {G : SimpleGraph V}

/-- The set of points drawn for the edge `uv`. -/
def ArcDrawing.edgeSet (D : ArcDrawing G) (u v : V) : Set ℝ² := chainSet (D.arc u v)

/-- No vertex of the graph lies on an edge that is not incident to it. -/
def ArcDrawing.NoVertexOnEdge (D : ArcDrawing G) : Prop :=
  ∀ ⦃u v w : V⦄, G.Adj u v → w ≠ u → w ≠ v → D.pos w ∉ D.edgeSet u v

/-- The local branches of the edge `uv` at the point `p`: the directions from `p` towards the
ends of the segments of the edge containing `p`. At an interior point of a segment there are two
opposite branches, and at a joint there are two branches, one along each adjacent segment. -/
def ArcDrawing.branches (D : ArcDrawing G) (u v : V) (p : ℝ²) : Set ℝ² :=
  {d | ∃ s ∈ chainSegs (D.arc u v), p ∈ segment ℝ s.1 s.2 ∧
    ((d = s.1 - p ∧ s.1 ≠ p) ∨ (d = s.2 - p ∧ s.2 ≠ p))}

/-- The determinant `a₀ b₁ - a₁ b₀`. -/
def det2 (a b : ℝ²) : ℝ := a 0 * b 1 - a 1 * b 0

/-- The four branches `a`, `b` (of one edge) and `c`, `d` (of the other) *alternate* around their
common point: the branches `c`, `d` leave on opposite sides of the line through the branch `a`
(and likewise for `b`), and conversely. For branches in general position this says that the cyclic
order around the point alternates between the two edges. -/
def Alternates (a b c d : ℝ²) : Prop :=
  det2 a c * det2 a d < 0 ∧ det2 b c * det2 b d < 0 ∧
  det2 c a * det2 c b < 0 ∧ det2 d a * det2 d b < 0

/-- The two edges `uv` and `xy` *cross properly* at `p`: each has exactly two branches at `p`,
and the branches of the two edges alternate around `p`. -/
def ArcDrawing.ProperCrossAt (D : ArcDrawing G) (u v x y : V) (p : ℝ²) : Prop :=
  ∃ a b c d, D.branches u v p = {a, b} ∧ a ≠ b ∧ D.branches x y p = {c, d} ∧ c ≠ d ∧
    Alternates a b c d

/-- A drawing is a *thrackle* if no vertex lies on a non-incident edge and every two distinct
edges meet in exactly one point: at a common endpoint if they share one, and at a proper crossing
otherwise. -/
def ArcDrawing.IsThrackle (D : ArcDrawing G) : Prop :=
  D.NoVertexOnEdge ∧
  ∀ ⦃u v x y : V⦄, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
    (D.edgeSet u v ∩ D.edgeSet x y).ncard = 1 ∧
    (({u, v} : Set V) ∩ {x, y} = ∅ →
      ∀ p ∈ D.edgeSet u v ∩ D.edgeSet x y, D.ProperCrossAt u v x y p)

/-- A finite graph is *thrackleable* if it has a drawing that is a thrackle. -/
def Thrackleable (G : SimpleGraph V) : Prop := ∃ D : ArcDrawing G, D.IsThrackle


/-! ### Sanity checks -/

/-- A drawing of a graph on `Fin n` by straight segments between the placed vertices. -/
def straightDrawing {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℝ²) (hf : Function.Injective f) :
    ArcDrawing G where
  pos := f
  arc u v := [f u, f v]
  pos_injective := hf
  arc_symm u v := rfl
  isArc u v huv := by
    refine ⟨rfl, rfl, le_rfl, ?_, ?_, ?_, ?_⟩
    · intro s hs
      simp [chainSegs] at hs
      subst hs
      exact fun h => huv.ne (hf h)
    · simp [hf.ne huv.ne]
    · intro s hs t ht hst
      simp [chainSegs] at hs ht
      exact absurd (hs.trans ht.symm) hst
    · intro s hs x hx
      simp [chainSegs] at hs
      subst hs
      simp at hx
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

/-- The edge set of a straight drawing is the segment between the endpoints. -/
@[category API, AMS 5]
lemma straightDrawing_edgeSet {n : ℕ} {G : SimpleGraph (Fin n)} {f : Fin n → ℝ²}
    {hf : Function.Injective f} (u v : Fin n) :
    (straightDrawing G f hf).edgeSet u v = segment ℝ (f u) (f v) := by
  show segment ℝ (f u) (f v) ∪ {f v} = segment ℝ (f u) (f v)
  exact Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr (right_mem_segment ℝ _ _))


/--
**Conway's thrackle conjecture.** Every finite thrackle has at most as many edges as vertices.
-/
@[category research open, AMS 5 52]
theorem conway_thrackle {V : Type} [Fintype V] (G : SimpleGraph V) (hG : Thrackleable G) :
    G.edgeSet.ncard ≤ Fintype.card V := by
  sorry

/-- The coordinates of a point of a segment are the corresponding convex combinations of the
coordinates of the endpoints. -/
@[category API, AMS 5 52]
lemma exists_coords_of_mem_segment {p a b : ℝ²} (h : p ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p 0 = (1 - t) * a 0 + t * b 0 ∧
      p 1 = (1 - t) * a 1 + t * b 1 := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht.1, ht.2, by simp [AffineMap.lineMap_apply]; ring, by simp [AffineMap.lineMap_apply]; ring⟩

/-- A single edge drawn as a straight segment is a thrackle. -/
@[category test, AMS 5 52]
theorem thrackleable_single_edge : Thrackleable (⊤ : SimpleGraph (Fin 2)) := by
  let f : Fin 2 → ℝ² := ![!₂[0, 0], !₂[1, 0]]
  have hf : Function.Injective f := by
    intro a b h
    have h0 := congrArg (fun q : ℝ² => q 0) h
    fin_cases a <;> fin_cases b <;> simp_all [f]
  refine ⟨straightDrawing _ f hf, ?_, ?_⟩
  · intro u v w huv hwu hwv
    exfalso
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
  · intro u v x y huv hxy hne
    exfalso
    have h1 : u ≠ v := huv.ne
    have h2 : x ≠ y := hxy.ne
    apply hne
    fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;> simp_all


/-- The path $0 - 1 - 2$. -/
def P3 : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s(1, 2)}
instance : DecidableRel P3.Adj := by unfold P3; infer_instance

/-- Placement of the path: $(0,0)$, $(1,0)$, $(2,1)$. -/
def f3 : Fin 3 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[2, 1]]
/-- The path drawn with straight segments. -/
def pathDrawing : ArcDrawing P3 :=
  straightDrawing _ f3 (by
    intro a b h
    have h0 := congrArg (fun q : ℝ² => q 0) h
    fin_cases a <;> fin_cases b <;> simp_all [f3])

/-- The straight-segment drawing of the path on three vertices is a thrackle. -/
@[category test, AMS 5 52]
theorem thrackleable_path3 : Thrackleable P3 := by
  refine ⟨pathDrawing, ?_, ?_⟩
  · intro u v w huv hwu hwv hw
    have hw' : f3 w ∈ segment ℝ (f3 u) (f3 v) := by
      have := hw
      rwa [show pathDrawing.edgeSet u v = segment ℝ (f3 u) (f3 v) from straightDrawing_edgeSet u v] at this
    obtain ⟨t, ht0, ht1, h0, h1⟩ := exists_coords_of_mem_segment hw'
    have key : ∀ u v w : Fin 3, P3.Adj u v → w ≠ u → w ≠ v →
        w = 0 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) ∨
        w = 2 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) := by decide
    rcases key u v w huv hwu hwv with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [f3] at h0 h1 <;> linarith
  · intro u v x y huv hxy hne
    have key : ∀ u v x y : Fin 3, P3.Adj u v → P3.Adj x y → s(u, v) ≠ s(x, y) →
        ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∧ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) ∨
        ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) := by decide
    have hinter : segment ℝ (f3 0) (f3 1) ∩ segment ℝ (f3 1) (f3 2) = {f3 1} := by
      apply Set.Subset.antisymm
      · rintro p ⟨hp1, hp2⟩
        obtain ⟨s, hs0, hs1, hsx, hsy⟩ := exists_coords_of_mem_segment hp1
        obtain ⟨t, ht0, ht1, htx, hty⟩ := exists_coords_of_mem_segment hp2
        simp [f3] at hsx hsy htx hty
        have ht : t = 0 := by linarith
        subst ht
        simp only [Set.mem_singleton_iff]
        ext i; fin_cases i <;> simp [f3] <;> linarith
      · rintro p rfl
        exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    have e1 : pathDrawing.edgeSet u v = segment ℝ (f3 u) (f3 v) := straightDrawing_edgeSet u v
    have e2 : pathDrawing.edgeSet x y = segment ℝ (f3 x) (f3 y) := straightDrawing_edgeSet x y
    rw [e1, e2]
    have hcard : (segment ℝ (f3 0) (f3 1) ∩ segment ℝ (f3 1) (f3 2)).ncard = 1 := by
      rw [hinter]; exact Set.ncard_singleton _
    have share : ¬ (({u, v} : Set (Fin 3)) ∩ {x, y} = ∅) → True := fun _ => trivial
    have goal_of : segment ℝ (f3 u) (f3 v) ∩ segment ℝ (f3 x) (f3 y) =
        segment ℝ (f3 0) (f3 1) ∩ segment ℝ (f3 1) (f3 2) →
        (segment ℝ (f3 u) (f3 v) ∩ segment ℝ (f3 x) (f3 y)).ncard = 1 ∧
        (({u, v} : Set (Fin 3)) ∩ {x, y} = ∅ →
          ∀ p ∈ segment ℝ (f3 u) (f3 v) ∩ segment ℝ (f3 x) (f3 y),
            pathDrawing.ProperCrossAt u v x y p) := by
      intro heq
      refine ⟨by rw [heq]; exact hcard, fun hemp => ?_⟩
      exfalso
      have hk := key u v x y huv hxy hne
      have h1 : (1 : Fin 3) ∈ ({u, v} : Set (Fin 3)) ∩ {x, y} := by
        rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      rw [hemp] at h1
      exact h1
    apply goal_of
    rcases key u v x y huv hxy hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [segment_symm]
    · rw [Set.inter_comm]
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [segment_symm]

/-- Placement of the triangle: $(0,0)$, $(1,0)$, $(0,1)$. -/
def g3 : Fin 3 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[0, 1]]
/-- The triangle drawn with straight sides. -/
def triDrawing : ArcDrawing (⊤ : SimpleGraph (Fin 3)) :=
  straightDrawing _ g3 (by
    intro a b h
    have h0 := congrArg (fun q : ℝ² => q 0) h
    have h1 := congrArg (fun q : ℝ² => q 1) h
    fin_cases a <;> fin_cases b <;> simp_all [g3])

@[category API, AMS 5 52]
lemma tri_inter_01_02 : segment ℝ (g3 0) (g3 1) ∩ segment ℝ (g3 0) (g3 2) = {g3 0} := by
  apply Set.Subset.antisymm
  · rintro p ⟨hp1, hp2⟩
    obtain ⟨s, hs0, hs1, hsx, hsy⟩ := exists_coords_of_mem_segment hp1
    obtain ⟨t, ht0, ht1, htx, hty⟩ := exists_coords_of_mem_segment hp2
    simp [g3] at hsx hsy htx hty
    simp only [Set.mem_singleton_iff]
    ext i; fin_cases i <;> simp [g3] <;> linarith
  · rintro p rfl
    exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

@[category API, AMS 5 52]
lemma tri_inter_01_12 : segment ℝ (g3 0) (g3 1) ∩ segment ℝ (g3 1) (g3 2) = {g3 1} := by
  apply Set.Subset.antisymm
  · rintro p ⟨hp1, hp2⟩
    obtain ⟨s, hs0, hs1, hsx, hsy⟩ := exists_coords_of_mem_segment hp1
    obtain ⟨t, ht0, ht1, htx, hty⟩ := exists_coords_of_mem_segment hp2
    simp [g3] at hsx hsy htx hty
    simp only [Set.mem_singleton_iff]
    ext i; fin_cases i <;> simp [g3] <;> linarith
  · rintro p rfl
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

@[category API, AMS 5 52]
lemma tri_inter_02_12 : segment ℝ (g3 0) (g3 2) ∩ segment ℝ (g3 1) (g3 2) = {g3 2} := by
  apply Set.Subset.antisymm
  · rintro p ⟨hp1, hp2⟩
    obtain ⟨s, hs0, hs1, hsx, hsy⟩ := exists_coords_of_mem_segment hp1
    obtain ⟨t, ht0, ht1, htx, hty⟩ := exists_coords_of_mem_segment hp2
    simp [g3] at hsx hsy htx hty
    simp only [Set.mem_singleton_iff]
    ext i; fin_cases i <;> simp [g3] <;> linarith
  · rintro p rfl
    exact ⟨right_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩

/-- Two distinct edges of the triangle, up to swapping endpoints and order. -/
@[category API, AMS 5 52]
lemma tri_cases : ∀ u v x y : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v →
    (⊤ : SimpleGraph (Fin 3)).Adj x y → s(u, v) ≠ s(x, y) →
    ((u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0) ∧ (x = 0 ∧ y = 2 ∨ x = 2 ∧ y = 0) ∨
     (u = 0 ∧ v = 2 ∨ u = 2 ∧ v = 0) ∧ (x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0)) ∨
    ((u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0) ∧ (x = 1 ∧ y = 2 ∨ x = 2 ∧ y = 1) ∨
     (u = 1 ∧ v = 2 ∨ u = 2 ∧ v = 1) ∧ (x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0)) ∨
    ((u = 0 ∧ v = 2 ∨ u = 2 ∧ v = 0) ∧ (x = 1 ∧ y = 2 ∨ x = 2 ∧ y = 1) ∨
     (u = 1 ∧ v = 2 ∨ u = 2 ∧ v = 1) ∧ (x = 0 ∧ y = 2 ∨ x = 2 ∧ y = 0))  := by
  intro u v x y huv hxy hne
  fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;> revert huv hxy hne <;> decide

/-- The triangle drawn with straight sides is a thrackle. -/
@[category test, AMS 5 52]
theorem thrackleable_triangle : Thrackleable (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨triDrawing, ?_, ?_⟩
  · intro u v w huv hwu hwv hw
    have hw' : g3 w ∈ segment ℝ (g3 u) (g3 v) := by
      have := hw
      rwa [show triDrawing.edgeSet u v = segment ℝ (g3 u) (g3 v) from straightDrawing_edgeSet u v] at this
    obtain ⟨t, ht0, ht1, h0, h1⟩ := exists_coords_of_mem_segment hw'
    have key : ∀ u v w : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v → w ≠ u → w ≠ v →
        (u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0) ∧ w = 2 ∨ (u = 0 ∧ v = 2 ∨ u = 2 ∧ v = 0) ∧ w = 1 ∨
        (u = 1 ∧ v = 2 ∨ u = 2 ∧ v = 1) ∧ w = 0 := by decide
    rcases key u v w huv hwu hwv with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [g3] at h0 h1 <;> linarith
  · intro u v x y huv hxy hne
    have e1 : triDrawing.edgeSet u v = segment ℝ (g3 u) (g3 v) := straightDrawing_edgeSet u v
    have e2 : triDrawing.edgeSet x y = segment ℝ (g3 x) (g3 y) := straightDrawing_edgeSet x y
    rw [e1, e2]
    have goal_of : ∀ w : Fin 3, segment ℝ (g3 u) (g3 v) ∩ segment ℝ (g3 x) (g3 y) = {g3 w} →
        w ∈ ({u, v} : Set (Fin 3)) ∩ {x, y} →
        (segment ℝ (g3 u) (g3 v) ∩ segment ℝ (g3 x) (g3 y)).ncard = 1 ∧
        (({u, v} : Set (Fin 3)) ∩ {x, y} = ∅ →
          ∀ p ∈ segment ℝ (g3 u) (g3 v) ∩ segment ℝ (g3 x) (g3 y),
            triDrawing.ProperCrossAt u v x y p) := by
      intro w heq hw
      refine ⟨by rw [heq]; exact Set.ncard_singleton _, fun hemp => ?_⟩
      rw [hemp] at hw
      exact hw.elim
    have key := tri_cases u v x y huv hxy hne
    rcases key with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    all_goals (rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact goal_of 0 (by simp [tri_inter_01_02]) (by decide)
    · exact goal_of 0 (by simp [tri_inter_01_02, segment_symm]) (by decide)
    · exact goal_of 0 (by simp [tri_inter_01_02, segment_symm]) (by decide)
    · exact goal_of 0 (by simp [tri_inter_01_02, segment_symm]) (by decide)
    · exact goal_of 0 (by rw [Set.inter_comm]; simp [tri_inter_01_02]) (by decide)
    · exact goal_of 0 (by rw [Set.inter_comm]; simp [tri_inter_01_02, segment_symm]) (by decide)
    · exact goal_of 0 (by rw [Set.inter_comm]; simp [tri_inter_01_02, segment_symm]) (by decide)
    · exact goal_of 0 (by rw [Set.inter_comm]; simp [tri_inter_01_02, segment_symm]) (by decide)
    · exact goal_of 1 (by simp [tri_inter_01_12]) (by decide)
    · exact goal_of 1 (by simp [tri_inter_01_12, segment_symm]) (by decide)
    · exact goal_of 1 (by simp [tri_inter_01_12, segment_symm]) (by decide)
    · exact goal_of 1 (by simp [tri_inter_01_12, segment_symm]) (by decide)
    · exact goal_of 1 (by rw [Set.inter_comm]; simp [tri_inter_01_12]) (by decide)
    · exact goal_of 1 (by rw [Set.inter_comm]; simp [tri_inter_01_12, segment_symm]) (by decide)
    · exact goal_of 1 (by rw [Set.inter_comm]; simp [tri_inter_01_12, segment_symm]) (by decide)
    · exact goal_of 1 (by rw [Set.inter_comm]; simp [tri_inter_01_12, segment_symm]) (by decide)
    · exact goal_of 2 (by simp [tri_inter_02_12]) (by decide)
    · exact goal_of 2 (by simp [tri_inter_02_12, segment_symm]) (by decide)
    · exact goal_of 2 (by simp [tri_inter_02_12, segment_symm]) (by decide)
    · exact goal_of 2 (by simp [tri_inter_02_12, segment_symm]) (by decide)
    · exact goal_of 2 (by rw [Set.inter_comm]; simp [tri_inter_02_12]) (by decide)
    · exact goal_of 2 (by rw [Set.inter_comm]; simp [tri_inter_02_12, segment_symm]) (by decide)
    · exact goal_of 2 (by rw [Set.inter_comm]; simp [tri_inter_02_12, segment_symm]) (by decide)
    · exact goal_of 2 (by rw [Set.inter_comm]; simp [tri_inter_02_12, segment_symm]) (by decide)

end ThrackleConjecture

#print axioms ThrackleConjecture.thrackleable_single_edge
#print axioms ThrackleConjecture.thrackleable_path3
#print axioms ThrackleConjecture.thrackleable_triangle
#print axioms ThrackleConjecture.conway_thrackle
