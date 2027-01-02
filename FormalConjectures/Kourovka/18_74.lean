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
# Problem 18.74

by A. Yu. Olshanskii

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.74.
-/

@[expose] public section

namespace Kourovka.«18.74»

/--
A group is elementary amenable if it belongs to the smallest class of groups containing all finite
groups and all abelian groups and closed under isomorphism, extensions, and directed unions.
This class is also closed under taking subgroups and quotients (Chou, 1980).
-/
inductive IsElementaryAmenable : (G : Type) → [Group G] → Prop
  | of_finite {G : Type} [Group G] [Finite G] : IsElementaryAmenable G
  | of_comm {G : Type} [Group G] (_ : IsMulCommutative G) : IsElementaryAmenable G
  | of_mulEquiv {G H : Type} [Group G] [Group H] (_ : G ≃* H)
      (_ : IsElementaryAmenable G) : IsElementaryAmenable H
  | extension {G : Type} [Group G] (N : Subgroup G) [N.Normal]
      (_ : IsElementaryAmenable N) (_ : IsElementaryAmenable (G ⧸ N)) :
      IsElementaryAmenable G
  | directedUnion {G : Type} [Group G] {ι : Type}
      (H : ι → Subgroup G) (_ : Directed (· ≤ ·) H)
      (_ : ∀ g : G, ∃ i, g ∈ H i) (_ : ∀ i, IsElementaryAmenable (H i)) :
      IsElementaryAmenable G

/--
Let $G$ be a finitely generated elementary amenable group which is not virtually nilpotent.
Does $G$ have a finitely generated metabelian section $H/N$ which is not virtually nilpotent?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_74 :
    ∀ (G : Type) (_ : Group G), Group.FG G → IsElementaryAmenable G →
      ¬ Group.IsVirtuallyNilpotent G →
      ∃ (H : Subgroup G) (N : Subgroup H) (_ : N.Normal),
        Group.FG (H ⧸ N) ∧ Subgroup.derivedSeries (H ⧸ N) 2 = ⊥ ∧
          ¬ Group.IsVirtuallyNilpotent (H ⧸ N) := by
  sorry

/-- Every finite group is elementary amenable. -/
@[category test, AMS 20]
theorem isElementaryAmenable_of_finite (G : Type) [Group G] [Finite G] :
    IsElementaryAmenable G :=
  .of_finite

end Kourovka.«18.74»
