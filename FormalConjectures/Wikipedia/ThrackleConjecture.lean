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
- L. Lovász, J. Pach, M. Szegedy,
  [*On Conway's thrackle conjecture*](https://cims.nyu.edu/~pach/publications/thrackle.pdf),
  Discrete Comput. Geom. 18 (1997), 369–376.

A *thrackle* is a drawing of a graph in the plane in which every pair of edges meets exactly once,
either at a common endpoint or at a proper crossing. Conway conjectured that a thrackle has at
most as many edges as vertices.

Every cycle other than the $4$-cycle can be drawn as a thrackle, so the bound would be sharp. The
conjecture is known for linear thrackles (edges drawn as straight segments) and for $x$-monotone
drawings, and every thrackle on $n$ vertices is known to have $O(n)$ edges, but the conjecture is
open in general.

In this file edges are drawn as *polygonal arcs* (polygonal chains), the piecewise linear form of
Jordan arcs. Restricting to polygonal arcs does not change which graphs are thrackleable:
[Filković, §2.1](https://arxiv.org/pdf/2612.01414#page=4) reduces drawings by Jordan arcs to polygonal
drawings, and redraws them so that each crossing lies in the interior of a segment of each edge.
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

/-- Normalize a nonzero vector in $\mathbb{R}^2$ to the unit circle. -/
noncomputable def unitDir (v : ℝ²) : ℝ² := ‖v‖⁻¹ • v

/-- Four nonzero branch vectors `a`, `b` (of one edge) and `c`, `d` (of the other) *alternate*
in cyclic order around their common point: their unit directions on the unit circle are pairwise
distinct and the open chords joining `unitDir a` to `unitDir b` and `unitDir c` to `unitDir d`
intersect. -/
def Alternates (a b c d : ℝ²) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
  [unitDir a, unitDir b, unitDir c, unitDir d].Nodup ∧
  (openSegment ℝ (unitDir a) (unitDir b) ∩ openSegment ℝ (unitDir c) (unitDir d)).Nonempty

/-- The two edges `uv` and `xy` *cross properly* at `p`: each has exactly two branches at `p`,
and the branches of the two edges alternate in cyclic order around `p`. -/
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

/--
**Conway's thrackle conjecture.** Every finite thrackle has at most as many edges as vertices.
-/
@[category research open, AMS 5 52]
theorem conway_thrackle {V : Type} [Fintype V] (G : SimpleGraph V) (hG : Thrackleable G) :
    G.edgeSet.ncard ≤ Fintype.card V := by
  sorry

/- ### Sanity checks -/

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

/-- The four cardinal branch directions alternate around the origin. -/
@[category test, AMS 5 52]
theorem alternates_cardinal :
    Alternates !₂[(1 : ℝ), 0] !₂[(-1 : ℝ), 0] !₂[(0 : ℝ), 1] !₂[(0 : ℝ), -1] := by
  have h1 : ‖!₂[(1 : ℝ), 0]‖ = 1 := by simp [EuclideanSpace.norm_eq]
  have h2 : ‖!₂[(-1 : ℝ), 0]‖ = 1 := by simp [EuclideanSpace.norm_eq]
  have h3 : ‖!₂[(0 : ℝ), 1]‖ = 1 := by simp [EuclideanSpace.norm_eq]
  have h4 : ‖!₂[(0 : ℝ), -1]‖ = 1 := by simp [EuclideanSpace.norm_eq]
  have hu1 : unitDir !₂[(1 : ℝ), 0] = !₂[1, 0] := by simp [unitDir, h1]
  have hu2 : unitDir !₂[(-1 : ℝ), 0] = !₂[-1, 0] := by simp [unitDir, h2]
  have hu3 : unitDir !₂[(0 : ℝ), 1] = !₂[0, 1] := by simp [unitDir, h3]
  have hu4 : unitDir !₂[(0 : ℝ), -1] = !₂[0, -1] := by simp [unitDir, h4]
  refine ⟨by intro h; simpa using congrArg (fun v : ℝ² => v 0) h,
    by intro h; simpa using congrArg (fun v : ℝ² => v 0) h,
    by intro h; simpa using congrArg (fun v : ℝ² => v 1) h,
    by intro h; simpa using congrArg (fun v : ℝ² => v 1) h, ?_, ?_⟩
  · rw [hu1, hu2, hu3, hu4]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h
    · have := congrArg (fun v : ℝ² => v 0) h; norm_num at this
    · have := congrArg (fun v : ℝ² => v 0) h; norm_num at this
    · have := congrArg (fun v : ℝ² => v 0) h; norm_num at this
    · have := congrArg (fun v : ℝ² => v 0) h; norm_num at this
    · have := congrArg (fun v : ℝ² => v 0) h; norm_num at this
    · have := congrArg (fun v : ℝ² => v 1) h; norm_num at this
  · rw [hu1, hu2, hu3, hu4]
    refine ⟨0, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩,
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩⟩
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp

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
    fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]

/-- Two independent edges drawn as the horizontal segment from $(-1,0)$ to $(1,0)$ and the
vertical segment from $(0,-1)$ to $(0,1)$. -/
def crossDrawing : ArcDrawing (SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1), s(2, 3)}) :=
  straightDrawing _ ![!₂[-1, 0], !₂[1, 0], !₂[0, -1], !₂[0, 1]] (by
    intro a b h
    have h0 := congrArg (fun q : ℝ² => q 0) h
    have h1 := congrArg (fun q : ℝ² => q 1) h
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (exfalso; revert h0 h1; norm_num))

/-- The horizontal and vertical unit segments cross properly at the origin: the branch
extraction yields the four cardinal directions, which alternate by `alternates_cardinal`. -/
@[category test, AMS 5 52]
theorem properCrossAt_axis_segments :
    crossDrawing.ProperCrossAt 0 1 2 3 0 := by
  have hb1 : crossDrawing.branches 0 1 0 = {!₂[(1 : ℝ), 0], !₂[(-1 : ℝ), 0]} := by
    ext d
    simp only [ArcDrawing.branches, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, hp, hd⟩
      simp [crossDrawing, straightDrawing, chainSegs] at hs
      subst hs
      rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · right; ext i; fin_cases i <;> simp
      · left; ext i; fin_cases i <;> simp
    · intro hd
      have hp : (0 : ℝ²) ∈ segment ℝ (!₂[(-1 : ℝ), 0]) !₂[1, 0] := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext i; fin_cases i <;> simp
      rcases hd with rfl | rfl
      · refine ⟨(!₂[(-1 : ℝ), 0], !₂[1, 0]), ?_, hp, Or.inr ⟨?_, ?_⟩⟩
        · simp [crossDrawing, straightDrawing, chainSegs]
        · ext i; fin_cases i <;> simp
        · intro h; have := congrArg (fun q : ℝ² => q 0) h; norm_num at this
      · refine ⟨(!₂[(-1 : ℝ), 0], !₂[1, 0]), ?_, hp, Or.inl ⟨?_, ?_⟩⟩
        · simp [crossDrawing, straightDrawing, chainSegs]
        · ext i; fin_cases i <;> simp
        · intro h; have := congrArg (fun q : ℝ² => q 0) h; norm_num at this
  have hb2 : crossDrawing.branches 2 3 0 = {!₂[(0 : ℝ), -1], !₂[(0 : ℝ), 1]} := by
    ext d
    simp only [ArcDrawing.branches, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, hp, hd⟩
      simp [crossDrawing, straightDrawing, chainSegs] at hs
      subst hs
      rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · left; ext i; fin_cases i <;> simp
      · right; ext i; fin_cases i <;> simp
    · intro hd
      have hp : (0 : ℝ²) ∈ segment ℝ (!₂[(0 : ℝ), -1]) !₂[0, 1] := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext i; fin_cases i <;> simp
      rcases hd with rfl | rfl
      · refine ⟨(!₂[(0 : ℝ), -1], !₂[0, 1]), ?_, hp, Or.inl ⟨?_, ?_⟩⟩
        · simp [crossDrawing, straightDrawing, chainSegs]
        · ext i; fin_cases i <;> simp
        · intro h; have := congrArg (fun q : ℝ² => q 1) h; norm_num at this
      · refine ⟨(!₂[(0 : ℝ), -1], !₂[0, 1]), ?_, hp, Or.inr ⟨?_, ?_⟩⟩
        · simp [crossDrawing, straightDrawing, chainSegs]
        · ext i; fin_cases i <;> simp
        · intro h; have := congrArg (fun q : ℝ² => q 1) h; norm_num at this
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := alternates_cardinal
  rw [Set.pair_comm (!₂[(0 : ℝ), -1])] at hb2
  refine ⟨!₂[1, 0], !₂[-1, 0], !₂[0, 1], !₂[0, -1], hb1, ?_, hb2, ?_, ha1, ha2, ha3, ha4,
    ha5, ha6⟩
  · intro h; have := congrArg (fun q : ℝ² => q 0) h; norm_num at this
  · intro h; have := congrArg (fun q : ℝ² => q 1) h; norm_num at this

end ThrackleConjecture
