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
# Problem 11.38

by S. V. Ivanov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.38.
-/

@[expose] public section

namespace Kourovka.«11.38»

/--
A group is *Noetherian* if it satisfies the maximal condition on subgroups, equivalently if
every subgroup is finitely generated.
-/
def IsNoetherianGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG

/--
Does there exist a finitely presented Noetherian group which is not almost polycyclic?

Here a Noetherian group is a group satisfying the maximal condition on subgroups.
-/
@[category research open, question, AMS 20]
theorem kourovka_11_38 :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ IsNoetherianGroup G ∧
      ¬ IsAlmostPolycyclic G := by
  sorry

end Kourovka.«11.38»
