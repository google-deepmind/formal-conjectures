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

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Directed cycles in digraphs

A directed cycle of a digraph `G` is encoded as a cyclic permutation `σ` of the vertices that
follows the arcs of `G`: every vertex `v` moved by `σ` has an arc `v → σ v`. The vertex set of
the cycle is the support of `σ`. In particular a directed cycle has at least two vertices, so a
loop is not a directed cycle, while a `2`-cycle `u → v → u` is one. Two directed cycles are
vertex-disjoint exactly when their permutations are disjoint (`Equiv.Perm.Disjoint`).
-/

@[expose] public section

namespace Digraph

variable {V : Type*}

/-- `σ` is a **directed cycle** of `G`: a cyclic permutation such that `G` has an arc from every
vertex moved by `σ` to its image under `σ`. The cycle visits exactly the vertices moved by `σ`,
and it has at least two vertices. -/
def IsDirectedCycle (G : Digraph V) (σ : Equiv.Perm V) : Prop :=
  σ.IsCycle ∧ ∀ v, σ v ≠ v → G.Adj v (σ v)

/-- A finite digraph with `k` pairwise vertex-disjoint directed cycles has at least `2 * k`
vertices. -/
theorem two_mul_le_card_of_isDirectedCycle [Fintype V] [DecidableEq V] {G : Digraph V} {k : ℕ}
    {σ : Fin k → Equiv.Perm V} (hσ : ∀ i, G.IsDirectedCycle (σ i))
    (hdisj : Pairwise fun i j => (σ i).Disjoint (σ j)) : 2 * k ≤ Fintype.card V := by
  calc 2 * k = ∑ _i : Fin k, 2 := by simp [mul_comm]
    _ ≤ ∑ i, (σ i).support.card :=
        Finset.sum_le_sum fun i _ => (hσ i).1.two_le_card_support
    _ = (Finset.univ.biUnion fun i => (σ i).support).card := by
        rw [Finset.card_biUnion]
        intro i _ j _ hij
        exact (hdisj hij).disjoint_support
    _ ≤ Fintype.card V := Finset.card_le_univ _

end Digraph
