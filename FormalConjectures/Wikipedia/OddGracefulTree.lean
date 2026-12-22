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
# Gnanajothi's odd-graceful tree conjecture

*References:*
- R. B. Gnanajothi, *Topics in Graph Theory*, Ph.D. thesis, Madurai Kamaraj University, 1991.
- J. A. Gallian, *A dynamic survey of graph labeling*, Electron. J. Combin., Dynamic Survey DS6
  (29th edition, 2026), Section 3.6.

A graph $G$ with $q$ edges is *odd-graceful* if there is an injection $f$ from its vertices to
$\{0, 1, \dots, 2q - 1\}$ such that the induced edge labels $|f(u) - f(v)|$ are exactly the odd
numbers $\{1, 3, 5, \dots, 2q - 1\}$.

Gnanajothi (1991) conjectured that every tree is odd-graceful. The conjecture is known for many
families of trees, for example caterpillars, lobsters, banana trees and trees of diameter at most
five, but it remains open in general.
-/

@[expose] public section

namespace OddGracefulTree

open SimpleGraph

/-- The label $|f(u) - f(v)|$ induced on an edge by a vertex labeling `f`, as a function on
unordered pairs. -/
def edgeDiff {V : Type*} (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => ((f u : ℤ) - f v).natAbs, fun u v => by
    show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
    rw [← Int.natAbs_neg, neg_sub]⟩

/-- `G` is *odd-graceful* if its vertices can be injectively labelled with numbers from
`0` to `2q - 1` (where `q` is the number of edges) so that the induced edge labels
`|f(u) - f(v)|` are exactly `1, 3, …, 2q - 1`. -/
def IsOddGraceful {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ 2 * G.edgeFinset.card - 1) ∧
    G.edgeFinset.image (edgeDiff f) =
      (Finset.range G.edgeFinset.card).image (fun i => 2 * i + 1)

/--
**Gnanajothi's odd-graceful tree conjecture (1991).** Every tree is odd-graceful.
-/
@[category research open, AMS 5]
theorem gnanajothi_odd_graceful_tree {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) : IsOddGraceful T := by
  sorry

/-- The single-vertex tree (with no edges) is odd-graceful, labelled by $0$. -/
@[category test, AMS 5]
theorem isOddGraceful_single : IsOddGraceful (⊥ : SimpleGraph (Fin 1)) := by
  refine ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b, fun _ => Nat.zero_le _, ?_⟩
  simp [SimpleGraph.edgeFinset]

/-- The path $0 - 1 - 2$. -/
def path3 : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
instance : DecidableRel path3.Adj := by unfold path3; infer_instance

/-- The path on three vertices is odd-graceful, via the labels $0, 3, 2$, which give the edge
labels $3$ and $1$. -/
@[category test, AMS 5]
theorem isOddGraceful_path3 : IsOddGraceful path3 := by
  refine ⟨![0, 3, 2], by decide, ?_, ?_⟩ <;> unfold path3 <;> decide

/-- The star with centre $0$ and leaves $1, 2, 3$. -/
def star4 : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3)}
instance : DecidableRel star4.Adj := by unfold star4; infer_instance

/-- The star on four vertices is odd-graceful, via the labels $0, 1, 3, 5$, which give the edge
labels $1, 3, 5$. -/
@[category test, AMS 5]
theorem isOddGraceful_star4 : IsOddGraceful star4 := by
  refine ⟨![0, 1, 3, 5], by decide, ?_, ?_⟩ <;> unfold star4 <;> decide

end OddGracefulTree

#print axioms OddGracefulTree.isOddGraceful_single
#print axioms OddGracefulTree.isOddGraceful_path3
#print axioms OddGracefulTree.isOddGraceful_star4
