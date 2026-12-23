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
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Induced out-degrees and out-degree partitions of digraphs

This file defines induced out-degrees (`Digraph.outDegreeIn`), minimum out-degree predicates
(`Digraph.HasMinOutDegreeIn`, `Digraph.HasMinOutDegree`), and out-degree vertex partitions
(`Digraph.HasOutDegreePartition`) for Mathlib's `Digraph`.
-/

namespace Digraph

/-- The complete loopless digraph on `V`, containing a directed edge `u → v` for all `u ≠ v`. -/
def completeLoopless (V : Type*) : Digraph V where
  Adj u v := u ≠ v

instance completeLoopless_decidableRel {V : Type*} [DecidableEq V] :
    DecidableRel (completeLoopless V).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v))

/-- The out-degree of vertex `v` inside the induced subdigraph on `S`. -/
def outDegreeIn {V : Type*} [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (S : Finset V) (v : V) : ℕ :=
  (S.filter (D.Adj v)).card

/-- The induced subdigraph `D[S]` is nonempty and has minimum out-degree at least `k`. -/
def HasMinOutDegreeIn {V : Type*} [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (S : Finset V) (k : ℕ) : Prop :=
  S.Nonempty ∧ ∀ v ∈ S, k ≤ D.outDegreeIn S v

/-- The digraph `D` is nonempty and has minimum out-degree at least `k`. -/
def HasMinOutDegree {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (k : ℕ) : Prop :=
  D.HasMinOutDegreeIn Finset.univ k

/-- The vertex set of `D` can be partitioned into two disjoint nonempty parts `A` and `B`
such that `D[A]` has minimum out-degree at least `s` and `D[B]` has minimum out-degree at
least `t`. -/
def HasOutDegreePartition {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (s t : ℕ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Finset.univ ∧
    D.HasMinOutDegreeIn A s ∧ D.HasMinOutDegreeIn B t

/-- Any nonempty vertex subset inducing minimum out-degree at least `k` in a loopless digraph
must contain at least `k + 1` vertices. -/
theorem card_ge_succ_of_hasMinOutDegreeIn {V : Type*} [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (hloop : ∀ v, ¬ D.Adj v v) {S : Finset V} {k : ℕ}
    (hS : D.HasMinOutDegreeIn S k) : k + 1 ≤ S.card := by
  obtain ⟨⟨v, hv⟩, hdeg⟩ := hS
  have hsub : S.filter (D.Adj v) ⊆ S.erase v := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_erase]
    refine ⟨?_, hw.1⟩
    rintro rfl
    exact hloop w hw.2
  have hcard : D.outDegreeIn S v ≤ (S.erase v).card := Finset.card_le_card hsub
  have herase : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hv⟩
  have hkv : k ≤ D.outDegreeIn S v := hdeg v hv
  omega

/-- Every vertex `v ∈ S` has induced out-degree `S.card - 1` in the complete loopless
digraph. -/
theorem completeLoopless_outDegreeIn {V : Type*} [DecidableEq V] {S : Finset V} {v : V}
    (hv : v ∈ S) :
    (completeLoopless V).outDegreeIn S v = S.card - 1 := by
  have heq : S.filter ((completeLoopless V).Adj v) = S.erase v := by
    ext w
    rw [Finset.mem_filter, Finset.mem_erase]; exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, Ne.symm h1⟩⟩
  unfold outDegreeIn
  rw [heq, Finset.card_erase_of_mem hv]

end Digraph
