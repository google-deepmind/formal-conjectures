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
# Problem 12.48

by V. D. Mazurov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 12.48.
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Archive 11.52, for the definition
  of a sharply doubly transitive permutation group.
-/

@[expose] public section

namespace Kourovka.«12.48»

/-- Following Archive 11.52, $G$ is *sharply doubly transitive* if for any two pairs of distinct
points there is exactly one element of $G$ taking the first pair to the second. -/
def IsSharplyDoublyTransitive {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∀ α β γ δ : Ω, α ≠ β → γ ≠ δ →
    ∃! g : G, (g : Equiv.Perm Ω) α = γ ∧ (g : Equiv.Perm Ω) β = δ

/-- A permutation group is *regular* if for any two points there is exactly one element taking
the first point to the second. -/
def IsRegular {Ω : Type*} (N : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∀ α β : Ω, ∃! g : N, (g : Equiv.Perm Ω) α = β

/--
(a) Does a sharply doubly transitive permutation group possess a regular normal subgroup if a
point stabilizer is locally finite?

The underlying set has at least two points. A group is locally finite if every finitely generated
subgroup is finite.
-/
@[category research open, question, AMS 20]
theorem kourovka_12_48a :
    ∀ (Ω : Type) [Nontrivial Ω] (G : Subgroup (Equiv.Perm Ω)),
      IsSharplyDoublyTransitive G →
      ∀ α : Ω,
        (∀ s : Finset (MulAction.stabilizer G α),
          Finite (Subgroup.closure (s : Set (MulAction.stabilizer G α)))) →
        ∃ N : Subgroup G, N.Normal ∧ IsRegular (N.map G.subtype) := by
  sorry

/--
(b) Does a sharply doubly transitive permutation group possess a regular normal subgroup if a
point stabilizer has an abelian subgroup of finite index?

The underlying set has at least two points. An affirmative answer is known in permutation
characteristic $0$ (F. O. Wagner, 2022).
-/
@[category research open, question, AMS 20]
theorem kourovka_12_48b :
    ∀ (Ω : Type) [Nontrivial Ω] (G : Subgroup (Equiv.Perm Ω)),
      IsSharplyDoublyTransitive G →
      ∀ α : Ω,
        (∃ A : Subgroup (MulAction.stabilizer G α), IsMulCommutative A ∧ A.FiniteIndex) →
        ∃ N : Subgroup G, N.Normal ∧ IsRegular (N.map G.subtype) := by
  sorry

/-- The trivial permutation group is regular on a set with one point. -/
@[category test, AMS 20]
theorem isRegular_bot_unit : IsRegular (⊥ : Subgroup (Equiv.Perm Unit)) := by
  intro α β
  refine ⟨1, Subsingleton.elim _ _, ?_⟩
  intro g _
  exact Subsingleton.elim _ _

end Kourovka.«12.48»
