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
# Problem 5.25

by V. M. Kopytov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 5.25.
-/

@[expose] public section

namespace Kourovka.«5.25»

/--
Prove that the factor-group of any soluble linearly ordered group by its derived subgroup is
non-periodic.

The group is assumed nontrivial, since the trivial group has trivial abelianization. A linearly
ordered group is a group with a linear order invariant under multiplication on both sides.
-/
@[category research open, question, AMS 6 20]
theorem kourovka_5_25 :
    ∀ (G : Type) [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G],
      Nontrivial G → Group.IsSolvable G → ¬ IsMulTorsion (G ⧸ commutator G) := by
  sorry

/-- The abelianization of a commutative group is isomorphic to the group itself. -/
@[category test, AMS 20]
theorem abelianization_comm (G : Type*) [CommGroup G] :
    Nonempty (G ≃* Group.Abelianization G) :=
  ⟨Group.Abelianization.equivOfComm⟩

end Kourovka.«5.25»
