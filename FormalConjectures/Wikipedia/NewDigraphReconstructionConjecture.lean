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
# The new digraph reconstruction conjecture

Harary (1964) extended the reconstruction conjecture to directed graphs: a digraph on at least
five vertices should be determined by its deck of vertex-deleted subdigraphs. Stockmeyer
(1977) disproved this digraph reconstruction conjecture with infinite families of
counterexamples, including tournaments. In 1979 Ramachandran proposed a weaker version, the
*new digraph reconstruction conjecture* (also called the *degree associated reconstruction
conjecture*): if two digraphs $D$ and $E$ admit a bijection $f$ between their vertex sets such
that for every vertex $v$, the vertex-deleted subdigraphs $D - v$ and $E - f(v)$ are isomorphic
*and* $v$ and $f(v)$ have the same out-degree and the same in-degree, then $D$ and $E$ are
isomorphic.

Digraphs here are understood in Harary's sense, with arcs joining distinct vertices, so both
digraphs are assumed to have irreflexive adjacency (Mathlib's `Digraph` otherwise permits
self-loops). For undirected graphs on at least three vertices the degree condition is automatic, so
the new digraph reconstruction conjecture implies the reconstruction conjecture.
All known counterexamples to the digraph
reconstruction conjecture satisfy it, and no counterexample to it is known.

*References:*
* [Wikipedia: New digraph reconstruction conjecture](https://en.wikipedia.org/wiki/New_digraph_reconstruction_conjecture)
* [Ra79] S. Ramachandran, *A digraph reconstruction conjecture*, Graph Theory Newsletter 8
  (1979).
* [Ra81] S. Ramachandran, *On a new digraph reconstruction conjecture*, J. Combin. Theory
  Ser. B 31 (1981), 143--149.
* [St77] P. K. Stockmeyer, *The falsity of the reconstruction conjecture for tournaments*,
  J. Graph Theory 1 (1977), 19--25.
-/

@[expose] public section

namespace NewDigraphReconstructionConjecture

variable {V W : Type*}

/-- A digraph isomorphism, described as a bijection of vertex sets that preserves and reflects
adjacency. -/
def IsDigraphIso (D : Digraph V) (E : Digraph W) (f : V ≃ W) : Prop :=
  ∀ a b, D.Adj a b ↔ E.Adj (f a) (f b)

/-- Two digraphs are isomorphic if some digraph isomorphism exists between them. -/
def DigraphIsomorphic (D : Digraph V) (E : Digraph W) : Prop :=
  ∃ f : V ≃ W, IsDigraphIso D E f

/-- The subdigraph of `D` induced on the vertices other than `v` (the vertex-deleted
subdigraph `D - v`). -/
def deleteVertex (D : Digraph V) (v : V) : Digraph {x : V // x ≠ v} where
  Adj a b := D.Adj a.1 b.1

/-- The out-degree of `v` in `D`: the number of vertices `w` with an arc from `v` to `w`. -/
noncomputable def outDegree (D : Digraph V) (v : V) : ℕ :=
  {w | D.Adj v w}.ncard

/-- The in-degree of `v` in `D`: the number of vertices `w` with an arc from `w` to `v`. -/
noncomputable def inDegree (D : Digraph V) (v : V) : ℕ :=
  {w | D.Adj w v}.ncard

/-- Two digraphs are **degree associated hypomorphic** if there is a bijection `σ` between
their vertex sets such that for every vertex `v`, the vertex-deleted subdigraphs `D - v` and
`E - σ v` are isomorphic, and `v` and `σ v` have the same out-degree and the same in-degree. -/
def DegreeAssociatedHypomorphic (D : Digraph V) (E : Digraph W) : Prop :=
  ∃ σ : V ≃ W, ∀ v : V,
    DigraphIsomorphic (deleteVertex D v) (deleteVertex E (σ v)) ∧
    outDegree D v = outDegree E (σ v) ∧ inDegree D v = inDegree E (σ v)

/--
**The new digraph reconstruction conjecture** (Ramachandran, 1979).

Any two finite digraphs without self-loops that are degree associated hypomorphic are isomorphic.
-/
@[category research open, AMS 5]
theorem new_digraph_reconstruction_conjecture [Fintype V] [Fintype W]
    (D : Digraph V) (E : Digraph W) [Std.Irrefl D.Adj] [Std.Irrefl E.Adj]
    (h : DegreeAssociatedHypomorphic D E) :
    DigraphIsomorphic D E := by
  sorry

/-! ### API lemmas -/

/-- Digraph isomorphism is reflexive. -/
@[category API, AMS 5]
theorem digraphIsomorphic_refl (D : Digraph V) : DigraphIsomorphic D D :=
  ⟨Equiv.refl V, fun _ _ => Iff.rfl⟩

/-- Digraph isomorphism is symmetric. -/
@[category API, AMS 5]
theorem DigraphIsomorphic.symm {D : Digraph V} {E : Digraph W} (h : DigraphIsomorphic D E) :
    DigraphIsomorphic E D := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.symm, fun a b => by simpa using (hf (f.symm a) (f.symm b)).symm⟩

/-- A digraph isomorphism preserves out-degrees. -/
@[category API, AMS 5]
theorem IsDigraphIso.outDegree_eq {D : Digraph V} {E : Digraph W} {f : V ≃ W}
    (hf : IsDigraphIso D E f) (v : V) : outDegree D v = outDegree E (f v) := by
  unfold outDegree
  have : {w | D.Adj v w} = f ⁻¹' {w | E.Adj (f v) w} := by
    ext w
    simp [hf v w]
  rw [this, Set.ncard_preimage_of_injective_subset_range f.injective
    (by rw [Equiv.range_eq_univ]; exact Set.subset_univ _)]

/-- A digraph isomorphism preserves in-degrees. -/
@[category API, AMS 5]
theorem IsDigraphIso.inDegree_eq {D : Digraph V} {E : Digraph W} {f : V ≃ W}
    (hf : IsDigraphIso D E f) (v : V) : inDegree D v = inDegree E (f v) := by
  unfold inDegree
  have : {w | D.Adj w v} = f ⁻¹' {w | E.Adj w (f v)} := by
    ext w
    simp [hf w v]
  rw [this, Set.ncard_preimage_of_injective_subset_range f.injective
    (by rw [Equiv.range_eq_univ]; exact Set.subset_univ _)]

/-- A digraph isomorphism restricts to an isomorphism between corresponding vertex-deleted
subdigraphs. -/
@[category API, AMS 5]
theorem IsDigraphIso.deleteVertex {D : Digraph V} {E : Digraph W} {f : V ≃ W}
    (hf : IsDigraphIso D E f) (v : V) :
    DigraphIsomorphic (NewDigraphReconstructionConjecture.deleteVertex D v)
      (NewDigraphReconstructionConjecture.deleteVertex E (f v)) := by
  refine ⟨f.subtypeEquiv fun x => ?_, fun a b => hf a.1 b.1⟩
  constructor
  · intro hx h
    exact hx (f.injective h)
  · intro hx h
    exact hx (by simpa using congrArg f h)

/-- Isomorphic digraphs are degree associated hypomorphic. -/
@[category API, AMS 5]
theorem DegreeAssociatedHypomorphic.of_isomorphic {D : Digraph V} {E : Digraph W}
    (h : DigraphIsomorphic D E) : DegreeAssociatedHypomorphic D E := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun v => ⟨hf.deleteVertex v, hf.outDegree_eq v, hf.inDegree_eq v⟩⟩

/-! ### Sanity checks -/

/-- Any digraph is degree associated hypomorphic to itself. -/
@[category test, AMS 5]
theorem degreeAssociatedHypomorphic_self (D : Digraph V) : DegreeAssociatedHypomorphic D D :=
  DegreeAssociatedHypomorphic.of_isomorphic (digraphIsomorphic_refl D)

/-- The out-degree of a vertex in the empty digraph is $0$. -/
@[category test, AMS 5]
theorem outDegree_emptyDigraph (v : V) : outDegree (Digraph.emptyDigraph V) v = 0 := by
  simp [outDegree, Digraph.emptyDigraph]

/-- Any two empty digraphs on finite vertex sets of the same size are isomorphic, so the
conjecture holds for them. -/
@[category test, AMS 5]
theorem emptyDigraph_isomorphic [Fintype V] [Fintype W] (h : Fintype.card V = Fintype.card W) :
    DigraphIsomorphic (Digraph.emptyDigraph V) (Digraph.emptyDigraph W) :=
  ⟨Fintype.equivOfCardEq h, fun _ _ => Iff.rfl⟩

/-- The directed $3$-cycle $0 \to 1 \to 2 \to 0$. -/
def directedCycle3 : Digraph (Fin 3) where
  Adj a b := b = a + 1

/-- In the directed $3$-cycle every vertex has out-degree $1$. -/
@[category test, AMS 5]
theorem outDegree_directedCycle3 (v : Fin 3) : outDegree directedCycle3 v = 1 := by
  have : {w | directedCycle3.Adj v w} = {v + 1} := by
    ext w
    simp [directedCycle3]
  rw [outDegree, this, Set.ncard_singleton]

/-- In the directed $3$-cycle every vertex has in-degree $1$. -/
@[category test, AMS 5]
theorem inDegree_directedCycle3 (v : Fin 3) : inDegree directedCycle3 v = 1 := by
  have : {w | directedCycle3.Adj w v} = {v - 1} := by
    ext w
    simp only [directedCycle3, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [h, add_sub_cancel_right]
    · intro h
      rw [h, sub_add_cancel]
  rw [inDegree, this, Set.ncard_singleton]

/-- The directed $3$-cycle and its reverse $0 \to 2 \to 1 \to 0$ are isomorphic, via
$x \mapsto -x$. -/
@[category test, AMS 5]
theorem directedCycle3_isomorphic_reverse :
    DigraphIsomorphic directedCycle3 ⟨fun a b : Fin 3 => a = b + 1⟩ := by
  refine ⟨Equiv.neg (Fin 3), fun a b => ?_⟩
  show b = a + 1 ↔ -a = -b + 1
  decide +revert

end NewDigraphReconstructionConjecture
