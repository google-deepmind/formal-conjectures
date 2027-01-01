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
public import FormalConjectures.Wikipedia.UnionClosed

/-!
# Mathoverflow 480370

Consider a union-closed family $\mathcal{F}$ of more than one finite set. It is conjectured that
there exist $A, B \in \mathcal{F}$ such that $A \setminus B$ is nonempty and is contained in at
least half of the members of $\mathcal{F}$. This implies the union-closed sets conjecture.
The question asks whether there is a counterexample and, otherwise, whether the union-closed
sets conjecture implies this stronger statement.

*References:*
- [mathoverflow/480370](https://mathoverflow.net/questions/480370), asked by user
  [*Fabius Wiesner*](https://mathoverflow.net/users/136218/fabius-wiesner).
-/

@[expose] public section

namespace Mathoverflow480370

/-- The proposed strengthening: every finite union-closed family with more than one member
contains sets $A$ and $B$ such that $A \setminus B$ is a nonempty subset of at least half of
the members of the family. -/
def StrongConjecture : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    1 < F.card → UnionClosed.IsUnionClosed F →
      ∃ A ∈ F, ∃ B ∈ F, (A \ B).Nonempty ∧
        F.card ≤ 2 * (F.filter fun C => A \ B ⊆ C).card

/-- The union-closed sets conjecture, stated for families of finite sets. -/
def UnionClosedConjecture : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    UnionClosed.IsUnionClosed F → (∃ A ∈ F, A.Nonempty) →
      ∃ x : α, F.card ≤ 2 * (F.filter fun C => x ∈ C).card

/-- Is there a counterexample to the proposed strengthening of the union-closed sets
conjecture? -/
@[category research open, question, AMS 5]
theorem mathoverflow_480370 : ¬ StrongConjecture := by
  sorry

/-- Does the union-closed sets conjecture imply the proposed strengthening? -/
@[category research open, question, AMS 5]
theorem mathoverflow_480370.variants.implied :
    UnionClosedConjecture → StrongConjecture := by
  sorry

end Mathoverflow480370
