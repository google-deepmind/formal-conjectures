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
# Problem 11.102

by J. Wiegold

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.102.
-/

@[expose] public section

namespace Kourovka.«11.102»

/--
A group is *residually soluble* if for every non-identity element there is a normal subgroup
not containing it whose quotient is soluble.
-/
def IsResiduallySolvable (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (N : Subgroup G) (_ : N.Normal), g ∉ N ∧ Group.IsSolvable (G ⧸ N)

/--
Does there exist a residually soluble but insoluble group satisfying the maximum condition on
subgroups?

The maximum condition on subgroups says that every subgroup is finitely generated.
-/
@[category research open, question, AMS 20]
theorem kourovka_11_102 :
    ∃ (G : Type) (_ : Group G), IsResiduallySolvable G ∧ ¬ Group.IsSolvable G ∧
      ∀ H : Subgroup G, H.FG := by
  sorry

end Kourovka.«11.102»
