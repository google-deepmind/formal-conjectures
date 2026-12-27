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
# The Brin–Sapir conjecture

Kourovka Notebook Problem 21.144 records the Brin–Sapir conjecture: every subgroup of
Thompson's group $F$ is either elementary amenable or else contains a subgroup isomorphic
to $F$.

Thompson's group $F$ is the group with presentation
$\langle x_0,x_1\mid [x_0 x_1^{-1},x_0^{-1}x_1 x_0]=[x_0 x_1^{-1},x_0^{-2}x_1 x_0^2]=1\rangle$.
A group is elementary amenable if it belongs to the smallest class that contains every finite
group and every abelian group and is closed under isomorphism, extensions, and directed unions
of subgroups. The December 2026 Kourovka Notebook lists Problem 21.144 with no solution
comment.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 21.144.
- M. G. Brin, *Elementary amenable subgroups of R. Thompson's group $F$*, Internat. J.
  Algebra Comput. **15** (2005), 619--642.
- M. Sapir, *Some group theory problems*, Internat. J. Algebra Comput. **17** (2007),
  1189--1214. Problem 6.2.
- C. Bleak, M. G. Brin, and J. T. Moore, *Complexity among the finitely generated subgroups
  of Thompson's group*, J. Comb. Algebra **5** (2021), 1--58.
-/

@[expose] public section

namespace BrinSapirConjecture

/-- The two standard relators in the finite presentation of Thompson's group $F$. -/
def thompsonFRelations : Set (FreeGroup (Fin 2)) :=
  let x0 : FreeGroup (Fin 2) := FreeGroup.of 0
  let x1 : FreeGroup (Fin 2) := FreeGroup.of 1
  let comm := fun u v : FreeGroup (Fin 2) => u * v * u⁻¹ * v⁻¹
  {comm (x0 * x1⁻¹) (x0⁻¹ * x1 * x0),
    comm (x0 * x1⁻¹) ((x0 ^ 2)⁻¹ * x1 * x0 ^ 2)}

/-- Thompson's group $F$, defined by its standard finite presentation on two generators. -/
abbrev ThompsonF :=
  PresentedGroup thompsonFRelations

/-- A group is elementary amenable if it lies in the smallest class that contains every finite
group and every abelian group and is closed under isomorphism, extensions, and directed unions
of subgroups. -/
inductive IsElementaryAmenable : (G : Type) → [Group G] → Prop
  | of_finite {G : Type} [Group G] [Finite G] : IsElementaryAmenable G
  | of_comm {G : Type} [CommGroup G] : IsElementaryAmenable G
  | of_mulEquiv {G H : Type} [Group G] [Group H] (_ : G ≃* H)
      (_ : IsElementaryAmenable G) : IsElementaryAmenable H
  | extension {G : Type} [Group G] (N : Subgroup G) [N.Normal]
      (_ : IsElementaryAmenable N) (_ : IsElementaryAmenable (G ⧸ N)) :
      IsElementaryAmenable G
  | directedUnion {G : Type} [Group G] {ι : Type}
      (H : ι → Subgroup G) (_ : Directed (· ≤ ·) H)
      (_ : ∀ g : G, ∃ i, g ∈ H i) (_ : ∀ i, IsElementaryAmenable (H i)) :
      IsElementaryAmenable G

/-- Every finite group is elementary amenable. -/
@[category test, AMS 20]
theorem isElementaryAmenable_of_finite (G : Type) [Group G] [Finite G] :
    IsElementaryAmenable G :=
  .of_finite

/-- Every abelian group is elementary amenable. -/
@[category test, AMS 20]
theorem isElementaryAmenable_of_comm (G : Type) [CommGroup G] :
    IsElementaryAmenable G :=
  .of_comm

/-- Elementary amenability is invariant under group isomorphism. -/
@[category test, AMS 20]
theorem isElementaryAmenable_of_mulEquiv {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (hG : IsElementaryAmenable G) : IsElementaryAmenable H :=
  .of_mulEquiv e hG

/-- The trivial subgroup of Thompson's group $F$ is elementary amenable. -/
@[category test, AMS 20]
theorem isElementaryAmenable_bot_thompsonF :
    IsElementaryAmenable (⊥ : Subgroup ThompsonF) :=
  .of_finite

/-- Thompson's group $F$ contains a subgroup isomorphic to itself. -/
@[category test, AMS 20]
theorem thompsonF_contains_copy :
    ∃ K : Subgroup ThompsonF, Nonempty (K ≃* ThompsonF) :=
  ⟨⊤, ⟨Subgroup.topEquiv⟩⟩

/-- **Brin–Sapir conjecture / [Kourovka Notebook Problem 21.144](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt-2.pdf#page=207).** Every subgroup of
Thompson's group $F$ is either elementary amenable or else contains a subgroup isomorphic
to $F$. -/
@[category research open, AMS 20]
theorem brin_sapir_conjecture :
    ∀ H : Subgroup ThompsonF,
      IsElementaryAmenable H ∨ ∃ K : Subgroup H, Nonempty (K ≃* ThompsonF) := by
  sorry

end BrinSapirConjecture
