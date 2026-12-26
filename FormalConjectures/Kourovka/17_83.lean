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
# Problem 17.83

by R. Mikhailov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.83.
-/

@[expose] public section

namespace Kourovka.«17.83»

/-- A group is *residually nilpotent* if the intersection of its lower central series is trivial. -/
def IsResiduallyNilpotent (G : Type*) [Group G] : Prop :=
  ⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n = ⊥

/--
$f : E \to G$ exhibits $E$ as a *central extension* of $G$: $f$ is surjective and its kernel is
contained in the centre of $E$.
-/
def IsCentralExtension {E G : Type*} [Group E] [Group G] (f : E →* G) : Prop :=
  Function.Surjective f ∧ f.ker ≤ Subgroup.center E

/--
Does there exist a group $G$ such that every central extension of $G$ is residually nilpotent,
but some central extension of some central extension of $G$ is not residually nilpotent?

It suffices to consider groups in one universe. If a central extension is not residually
nilpotent, a nonidentity element lying in every term of its lower central series, together with
countably many witnesses and representatives of the quotient, generates a central extension of
cardinality at most that of the quotient plus $\aleph_0$ that is still not residually nilpotent.
The same reduction applies to a tower of two central extensions.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_83 :
    ∃ (G : Type) (_ : Group G),
      (∀ (E : Type) (_ : Group E) (f : E →* G),
        IsCentralExtension f → IsResiduallyNilpotent E) ∧
      ∃ (E : Type) (_ : Group E) (f : E →* G), IsCentralExtension f ∧
        ∃ (F : Type) (_ : Group F) (g : F →* E), IsCentralExtension g ∧
          ¬ IsResiduallyNilpotent F := by
  sorry

/-- The identity homomorphism is a central extension. -/
@[category test, AMS 20]
theorem centralExtension_id (G : Type*) [Group G] :
    IsCentralExtension (MonoidHom.id G) := by
  refine ⟨Function.surjective_id, ?_⟩
  intro a ha
  have : a = 1 := ha
  simp [this]

end Kourovka.«17.83»
