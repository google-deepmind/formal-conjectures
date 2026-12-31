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
# Problem 13.27

by L. S. Kazarin

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.27.
-/

@[expose] public section

namespace Kourovka.«13.27»

open scoped Pointwise

/--
(B. Amberg). Suppose that $G = AB = AC = BC$ for a group $G$ and its subgroups $A$, $B$, $C$.
Is $G$ a Chernikov group if $A$, $B$, $C$ are Chernikov groups?
-/
@[category research open, question, AMS 20]
theorem kourovka_13_27.parts.i :
    ∀ (G : Type) [Group G] (A B C : Subgroup G),
      (A : Set G) * (B : Set G) = Set.univ →
      (A : Set G) * (C : Set G) = Set.univ →
      (B : Set G) * (C : Set G) = Set.univ →
      IsChernikov A → IsChernikov B → IsChernikov C → IsChernikov G := by
  sorry

/--
(B. Amberg). Suppose that $G = AB = AC = BC$ for a group $G$ and its subgroups $A$, $B$, $C$.
Is $G$ almost polycyclic if $A$, $B$, $C$ are almost polycyclic?
-/
@[category research open, question, AMS 20]
theorem kourovka_13_27.parts.ii :
    ∀ (G : Type) [Group G] (A B C : Subgroup G),
      (A : Set G) * (B : Set G) = Set.univ →
      (A : Set G) * (C : Set G) = Set.univ →
      (B : Set G) * (C : Set G) = Set.univ →
      IsAlmostPolycyclic A → IsAlmostPolycyclic B → IsAlmostPolycyclic C →
      IsAlmostPolycyclic G := by
  sorry

/-- Every trivial group is almost polycyclic. -/
@[category test, AMS 20]
theorem isAlmostPolycyclic_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsAlmostPolycyclic G := by
  refine ⟨⊤, inferInstance, 0, fun _ => ⊥, rfl, ?_, ?_⟩
  · exact Subsingleton.elim _ _
  · intro i
    exact Fin.elim0 i

end Kourovka.«13.27»
