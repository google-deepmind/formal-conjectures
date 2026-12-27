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
# Problem 14.51

by A. N. Krasil'nikov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.51.
-/

@[expose] public section

namespace Kourovka.«14.51»

/-- $G$ is abelian-by-$\mathcal{X}$, for the property $\mathcal{X}$ of the quotient: $G$ has an
abelian normal subgroup $N$ such that $G/N$ satisfies $\mathcal{X}$. -/
def IsAbelianBy (G : Type) [Group G] (X : ∀ (Q : Type) [Group Q], Prop) : Prop :=
  ∃ (N : Subgroup G) (_ : N.Normal), IsMulCommutative N ∧ X (G ⧸ N)

/--
(a) Is there a finite basis for the identities of any abelian-by-nilpotent group?
-/
@[category research open, question, AMS 20]
theorem kourovka_14_51.parts.i :
    ∀ (G : Type) [Group G], IsAbelianBy G (fun Q _ => Group.IsNilpotent Q) →
      GroupIdentities.HasFiniteBasisOfIdentities G := by
  sorry

/--
(b) Is there a finite basis for the identities of any abelian-by-finite group?
-/
@[category research open, question, AMS 20]
theorem kourovka_14_51.parts.ii :
    ∀ (G : Type) [Group G], IsAbelianBy G (fun Q _ => Finite Q) →
      GroupIdentities.HasFiniteBasisOfIdentities G := by
  sorry

/--
(c) Is there a finite basis for the identities of any abelian-by-(finite nilpotent) group?
-/
@[category research open, question, AMS 20]
theorem kourovka_14_51.parts.iii :
    ∀ (G : Type) [Group G],
      IsAbelianBy G (fun Q _ => Finite Q ∧ Group.IsNilpotent Q) →
      GroupIdentities.HasFiniteBasisOfIdentities G := by
  sorry

/-- Every abelian group is abelian-by-nilpotent, since its quotient by itself is trivial. -/
@[category test, AMS 20]
theorem isAbelianBy_of_commGroup (G : Type) [CommGroup G] :
    IsAbelianBy G (fun Q _ => Group.IsNilpotent Q) := by
  refine ⟨⊤, inferInstance, inferInstance, ?_⟩
  infer_instance

end Kourovka.«14.51»
