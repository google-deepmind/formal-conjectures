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
# Problem 15.23

by V. V. Belyaev

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.23.
-/

@[expose] public section

namespace Kourovka.«15.23»

/-- A permutation group is *barely transitive* if it is infinite and transitive and every proper
subgroup has only finite orbits (Problem 15.20). -/
def IsBarelyTransitive {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  Infinite G ∧ MulAction.IsPretransitive G Ω ∧
    ∀ H : Subgroup G, H ≠ ⊤ → ∀ x : Ω, (MulAction.orbit H x).Finite

/-- A permutation group is *totally imprimitive* if every finite set of points is contained in
some finite block of the group. -/
def IsTotallyImprimitive {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∀ S : Set Ω, S.Finite → ∃ B : Set Ω, S ⊆ B ∧ B.Finite ∧ MulAction.IsBlock G B

/--
A transitive permutation group is said to be totally imprimitive if every finite set of points is
contained in some finite block of the group. Do there exist totally imprimitive barely transitive
groups that are not locally finite?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_23 :
    ∃ (Ω : Type) (G : Subgroup (Equiv.Perm Ω)),
      IsBarelyTransitive G ∧ IsTotallyImprimitive G ∧
        ¬ ∀ H : Subgroup G, H.FG → Finite H := by
  sorry

/-- In a totally imprimitive permutation group, every point lies in a finite block. -/
@[category test, AMS 20]
theorem exists_finite_block_mem {Ω : Type*} {G : Subgroup (Equiv.Perm Ω)}
    (hG : IsTotallyImprimitive G) (x : Ω) :
    ∃ B : Set Ω, x ∈ B ∧ B.Finite ∧ MulAction.IsBlock G B := by
  obtain ⟨B, hB, hfin, hblock⟩ := hG {x} (Set.finite_singleton x)
  exact ⟨B, hB (Set.mem_singleton x), hfin, hblock⟩

end Kourovka.«15.23»
