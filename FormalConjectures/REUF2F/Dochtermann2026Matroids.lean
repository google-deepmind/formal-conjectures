/-
Copyright 2027 The Formal Conjectures Authors.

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
# Matroids with cycle systems are regular

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Anton Dochtermann, Evan Huang, Kai Mawhinney, Suho Oh, and Yuchen Xu.
Origin: [Texas State University REU 2025](https://summerreu.wp.txstate.edu/home/123-2/).
Reference: A. Dochtermann, E. Huang, K. Mawhinney, S. Oh, and Y. Xu, *Matroids with cycle systems
are regular*, arXiv:2609.13361v1 (2026), 23 pp.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Dochtermann2026Matroids
open Finset

/-- The elements lying in exactly one member of the collection (Definition 2.13). -/
def uniqueUnion {α : Type*} (C : Finset (Set α)) : Set α :=
  {e | ∃! A, A ∈ C ∧ e ∈ A}

/-- A corank-sized set of circuits whose every nonempty subcollection has dependent unique union
(Definition 2.14 and p. 8). -/
def IsCircuitSystem {α : Type*} (M : Matroid α) (C : Finset (Set α)) : Prop :=
  #C = M.E.ncard - M.eRank.toNat ∧
    (∀ A ∈ C, M.IsCircuit A) ∧
    ∀ D : Finset (Set α), D ⊆ C → D.Nonempty → M.Dep (uniqueUnion D)

open scoped Classical in
/-- **Conjecture 7.5**. If the total unique union of a circuit system is a circuit, then the ground
elements contained in at least three system circuits are independent. -/
@[category research open, AMS 5]
theorem conjecture_7_5 {α : Type*} (M : Matroid α) [M.Finite]
    (C : Finset (Set α)) (hC : IsCircuitSystem M C)
    (hUnion : M.IsCircuit (uniqueUnion C)) :
    M.Indep {e ∈ M.E | 3 ≤ #{A ∈ C | e ∈ A}} := by
  sorry

end REUF2F.Dochtermann2026Matroids
