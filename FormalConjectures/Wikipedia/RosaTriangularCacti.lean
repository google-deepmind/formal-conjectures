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
# Rosa's conjecture on triangular cacti

*References:*
- [Wikipedia: Graceful labeling](https://en.wikipedia.org/wiki/Graceful_labeling)
- [Wikipedia: Cactus graph](https://en.wikipedia.org/wiki/Cactus_graph#Triangular_cactus)
- A. Rosa, *Cyclic Steiner Triple Systems and Labelings of Triangular Cacti*, Scientia 1 (1988),
  87–95.

A *triangular cactus* is a connected graph in which every cycle has length $3$ and every edge
lies on a cycle; equivalently, a connected graph whose blocks are all triangles.

A graph $G$ with $m$ edges is *graceful* if its vertices can be injectively labelled with
numbers from $\{0, \dots, m\}$ so that the edge labels $|f(u) - f(v)|$ are exactly
$\{1, \dots, m\}$. It is *near-graceful* if the vertices can be injectively labelled with
numbers from $\{0, \dots, m + 1\}$ so that the edge labels are exactly
$\{1, \dots, m - 1, m + 1\}$.

Rosa conjectured in 1988 that every triangular cactus is graceful or near-graceful.
-/

@[expose] public section

namespace RosaTriangularCacti

open SimpleGraph

/-- A *triangular cactus*: a connected graph in which every cycle has length `3` and every
edge lies on a triangle. -/
def IsTriangularCactus {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧
  (∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle → c.length = 3) ∧
  (∀ ⦃u v : V⦄, G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)

/--
**Rosa's conjecture (1988).** Every triangular cactus is graceful or near-graceful.
-/
@[category research open, AMS 5]
theorem rosa_triangular_cacti {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsTriangularCactus G) : IsGraceful G ∨ IsNearGraceful G := by
  sorry

/-- A single vertex is a triangular cactus: it is connected and has no edges or cycles. -/
@[category test, AMS 5]
theorem isTriangularCactus_single : IsTriangularCactus (⊥ : SimpleGraph (Fin 1)) := by
  refine ⟨⟨fun u v => ?_⟩, fun v c hc => ?_, fun u v h => ?_⟩
  · exact (Subsingleton.elim u v) ▸ SimpleGraph.Reachable.refl u
  · exfalso
    have h3 := hc.three_le_length
    have h0 : c.length = 0 := by
      cases c with
      | nil => rfl
      | cons h p => exact absurd h (by simp)
    omega
  · simp at h

/-- A cycle visits at most $|V|$ vertices. -/
@[category test, AMS 5]
private lemma cycle_length_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hc : c.IsCycle) : c.length ≤ Fintype.card V := by
  have hlen := hc.support_nodup.length_le_card
  have hs : c.support.tail.length = c.length := by simp [Walk.length_support]
  omega

/-- The triangle $K_3$ is a triangular cactus. -/
@[category test, AMS 5]
theorem isTriangularCactus_triangle : IsTriangularCactus (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨by decide, ?_, by decide⟩
  intro v c hc
  have h1 := hc.three_le_length
  have h2 := cycle_length_le_card hc
  simp at h2
  omega

/-- The triangle $K_3$ is graceful, via the labels $0, 1, 3$. -/
@[category test, AMS 5]
theorem isGraceful_triangle : IsGraceful (⊤ : SimpleGraph (Fin 3)) :=
  ⟨![0, 1, 3], by decide, by decide, by decide⟩

/-- The bowtie graph: two triangles 0-1-2 and 2-3-4 sharing the vertex 2. -/
def bowtie : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {s(0,1), s(1,2), s(0,2), s(2,3), s(3,4), s(2,4)}
instance : DecidableRel bowtie.Adj := by unfold bowtie; infer_instance

/-- The bowtie is near-graceful, via the labels $0, 2, 7, 3, 4$. (It is not graceful.) -/
@[category test, AMS 5]
theorem isNearGraceful_bowtie : IsNearGraceful bowtie :=
  ⟨![0, 2, 7, 3, 4], by decide, by decide, by decide⟩

/-- The $4$-cycle is not a triangular cactus, since none of its edges lies on a triangle. -/
@[category test, AMS 5]
theorem not_isTriangularCactus_cycleGraph_four : ¬ IsTriangularCactus (cycleGraph 4) := by
  rintro ⟨-, -, hedge⟩
  obtain ⟨w, hw1, hw2⟩ := hedge (u := 0) (v := 1) (by decide)
  revert hw1 hw2
  revert w
  decide

end RosaTriangularCacti
