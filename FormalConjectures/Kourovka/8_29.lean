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
# Problem 8.29

by L. A. Kurdachenko

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 8.29.
-/

@[expose] public section

namespace Kourovka.«8.29»

/-- A group is locally nilpotent if every finitely generated subgroup is nilpotent. -/
def IsLocallyNilpotentGroup (G : Type*) [Group G] : Prop :=
  ∀ S : Set G, S.Finite → Group.IsNilpotent (Subgroup.closure S)

/-- The weak maximal condition for normal subgroups: there is no infinite ascending chain of
normal subgroups in which each term has infinite index in the next. -/
def WeakMaxNormal (G : Type*) [Group G] : Prop :=
  ¬ ∃ N : ℕ → Subgroup G, (∀ i, (N i).Normal) ∧
    ∀ i, N i ≤ N (i + 1) ∧ (N i).relIndex (N (i + 1)) = 0

/--
Do there exist non-trivial locally nilpotent groups with trivial centre satisfying the weak
maximal condition for normal subgroups?

The trivial group is excluded, since it satisfies all of these conditions literally.
-/
@[category research open, question, AMS 20]
theorem kourovka_8_29 :
    ∃ (G : Type) (_ : Group G), Nontrivial G ∧ IsLocallyNilpotentGroup G ∧
      Subgroup.center G = ⊥ ∧ WeakMaxNormal G := by
  sorry

/-- Every nilpotent group is locally nilpotent. -/
@[category test, AMS 20]
theorem isLocallyNilpotentGroup_of_isNilpotent (G : Type*) [Group G] [Group.IsNilpotent G] :
    IsLocallyNilpotentGroup G := by
  intro S _
  infer_instance

end Kourovka.«8.29»
