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
# Mathoverflow 496458: Thrackle for trees

Suppose that we are given in the plane a set of $n$ points, $P$, and $m$ topological trees that
pairwise intersect exactly once, such that each leaf of each tree is from $P$. Is it true that
$m \le n$? If each tree consists of a single edge, this is Conway's thrackle conjecture. The
question is Conjecture 28 of Ágoston, Damásdi, Keszegh and Pálvölgyi, *Orientation of good
covers*.

Trees are drawn with edges as polygonal arcs, the piecewise linear form of Jordan arcs, and each
drawing is required to be an embedding: distinct edges of one tree meet only at a shared endpoint.

*References:*
- [mathoverflow/496458](https://mathoverflow.net/questions/496458)
- [arXiv:2206.01723](https://arxiv.org/abs/2206.01723), Conjecture 28.
-/

@[expose] public section

open Set EuclideanGeometry

namespace Mathoverflow496458

/-- The point set traced by the polygonal chain through the points of a list. -/
def chainSet : List ℝ² → Set ℝ²
  | [] => ∅
  | [a] => {a}
  | a :: b :: l => segment ℝ a b ∪ chainSet (b :: l)

/-- The ordered pairs of consecutive points of a list, i.e. the segments of the chain. -/
def chainSegs : List ℝ² → List (ℝ² × ℝ²)
  | a :: b :: l => (a, b) :: chainSegs (b :: l)
  | _ => []

/-- A list of points describes a *polygonal arc* from $a$ to $b$ if it starts at $a$, ends at
$b$, has at least one segment, and does not meet itself except at shared endpoints of consecutive
segments. -/
def IsPolygonalArc (l : List ℝ²) (a b : ℝ²) : Prop :=
  l.head? = some a ∧ l.getLast? = some b ∧ 2 ≤ l.length ∧
  (∀ s ∈ chainSegs l, s.1 ≠ s.2) ∧
  l.Nodup ∧
  (∀ s ∈ chainSegs l, ∀ t ∈ chainSegs l, s ≠ t →
    segment ℝ s.1 s.2 ∩ segment ℝ t.1 t.2 ⊆
      ({s.1, s.2} : Set ℝ²) ∩ ({t.1, t.2} : Set ℝ²)) ∧
  (∀ s ∈ chainSegs l, ∀ x ∈ l, x ∉ segment ℝ s.1 s.2 ∨ x = s.1 ∨ x = s.2)

/-- A drawing of a graph $G$ by polygonal arcs: vertices are placed injectively in the plane and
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

/-- The set of points drawn for the edge $uv$. -/
def ArcDrawing.edgeSet (D : ArcDrawing G) (u v : V) : Set ℝ² := chainSet (D.arc u v)

/-- The point set drawn for the whole graph. -/
def ArcDrawing.image (D : ArcDrawing G) : Set ℝ² :=
  {p | ∃ u v, G.Adj u v ∧ p ∈ D.edgeSet u v}

/-- The drawing is an embedding: no vertex lies on a non-incident edge, and two distinct edges
meet only at the positions of shared endpoints. -/
def ArcDrawing.IsEmbedding (D : ArcDrawing G) : Prop :=
  (∀ ⦃u v w : V⦄, G.Adj u v → w ≠ u → w ≠ v → D.pos w ∉ D.edgeSet u v) ∧
  ∀ ⦃u v x y : V⦄, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
    D.edgeSet u v ∩ D.edgeSet x y ⊆ D.pos '' (({u, v} : Set V) ∩ {x, y})

/-- A *topological tree* drawn in the plane: an embedded polygonal drawing of a finite tree with
at least one edge. -/
structure TopologicalTree where
  /-- The vertex type. -/
  V : Type
  [fintype : Fintype V]
  /-- The underlying abstract tree. -/
  tree : SimpleGraph V
  isTree : tree.IsTree
  [decidableAdj : DecidableRel tree.Adj]
  drawing : ArcDrawing tree
  embedding : drawing.IsEmbedding
  hasEdge : tree.edgeSet.Nonempty

attribute [instance] TopologicalTree.fintype TopologicalTree.decidableAdj

/-- The point set of a topological tree. -/
def TopologicalTree.image (T : TopologicalTree) : Set ℝ² := T.drawing.image

/-- The positions of the leaves (degree one vertices) of a topological tree. -/
def TopologicalTree.leaves (T : TopologicalTree) : Set ℝ² :=
  T.drawing.pos '' {v | T.tree.degree v = 1}

/-- The signed area of the parallelogram spanned by `u` and `v`. -/
def cross (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

/-- The dot product of `u` and `v`. -/
def dotp (u v : ℝ²) : ℝ := u 0 * v 0 + u 1 * v 1

/-- `x` lies strictly inside the open sector swept counterclockwise from the ray of `a` to the ray
of `b`. -/
def InOpenSectorCCW (a b x : ℝ²) : Prop :=
  if 0 < cross a b then 0 < cross a x ∧ 0 < cross x b
  else if cross a b < 0 then 0 < cross a x ∨ 0 < cross x b
  else if dotp a b < 0 then 0 < cross a x
  else False

open scoped Classical in
/-- The directions in which the segment `s` leaves the point `p`: one direction if `p` is an endpoint
of `s`, two opposite directions if `p` is an interior point of `s`, and none if `p` is not on `s`. -/
noncomputable def segDirs (s : ℝ² × ℝ²) (p : ℝ²) : Set ℝ² :=
  if p = s.1 then {s.2 - s.1}
  else if p = s.2 then {s.1 - s.2}
  else if p ∈ segment ℝ s.1 s.2 then {s.1 - p, s.2 - p}
  else ∅

/-- The directions of the branches of a topological tree leaving a point `p` of the plane. -/
noncomputable def TopologicalTree.dirs (T : TopologicalTree) (p : ℝ²) : Set ℝ² :=
  {d | ∃ u v, T.tree.Adj u v ∧ ∃ s ∈ chainSegs (T.drawing.arc u v), d ∈ segDirs s p}

/-- The branches of two sets of directions around a point alternate: some branch of the second set
enters each of the two sectors determined by two branches of the first set. -/
def DirectionsInterleave (DA DB : Set ℝ²) : Prop :=
  ∃ a₁ ∈ DA, ∃ a₂ ∈ DA, ∃ b₁ ∈ DB, ∃ b₂ ∈ DB,
    InOpenSectorCCW a₁ a₂ b₁ ∧ InOpenSectorCCW a₂ a₁ b₂

/-- Two topological trees meet properly at `p` if one of them ends (has a leaf) at `p`, or their
branches at `p` alternate around `p`, so that they cross rather than touch there. -/
def TopologicalTree.MeetsProperly (T₁ T₂ : TopologicalTree) (p : ℝ²) : Prop :=
  p ∈ T₁.leaves ∨ p ∈ T₂.leaves ∨ DirectionsInterleave (T₁.dirs p) (T₂.dirs p)

/-- Suppose $P$ is a set of $n$ points in the plane and $T_1, \ldots, T_m$ are topological trees
that pairwise intersect in exactly one point, each of whose leaves lies in $P$. As in the thrackle
conjecture, each such intersection is required to be proper: either one of the two trees ends there,
or the two trees cross (rather than touch) there. Is $m \le n$? -/
@[category research open, question, AMS 5 52]
theorem mathoverflow_496458 :
    ∀ (n m : ℕ) (P : Finset ℝ²), P.card = n → ∀ T : Fin m → TopologicalTree,
      (∀ i j, i ≠ j → ((T i).image ∩ (T j).image).ncard = 1) →
      (∀ i j, i ≠ j → ∀ p ∈ (T i).image ∩ (T j).image, (T i).MeetsProperly (T j) p) →
      (∀ i, (T i).leaves ⊆ P) →
      m ≤ n := by
  sorry

end Mathoverflow496458
