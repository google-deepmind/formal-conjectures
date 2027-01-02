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
# Problem 20.59

by A. Minasyan

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.59.

- [Mi21] A. Minasyan, *Virtual retraction properties in groups*, Int. Math. Res. Not. 2021,
  no. 17 (2021), 13434–13477.
-/

@[expose] public section

namespace Kourovka.«20.59»

/--
A subgroup $H$ of a group $G$ is a *retract* of a subgroup $K$ of $G$ if $H \leqslant K$ and there
is a homomorphism $K \to H$ that fixes every element of $H$.
-/
def IsRetractOf {G : Type*} [Group G] (H K : Subgroup G) : Prop :=
  ∃ h : H ≤ K, ∃ r : K →* H, ∀ x : H, r (Subgroup.inclusion h x) = x

/--
A subgroup $H$ of a group $G$ is a *virtual retract* of $G$ if $H$ is a retract of some
finite-index subgroup of $G$.
-/
def IsVirtualRetract {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∃ K : Subgroup G, K.FiniteIndex ∧ IsRetractOf H K

/-- A group is *virtually free* if it has a free subgroup of finite index. -/
def IsVirtuallyFree (G : Type*) [Group G] : Prop :=
  ∃ K : Subgroup G, K.FiniteIndex ∧ IsFreeGroup K

/--
(A. Minasyan). Is it true that every finitely generated subgroup of a finitely generated virtually
free group is a virtual retract?

This was answered affirmatively by [Minasyan, Theorem
1.1](https://arxiv.org/pdf/2603.17596v2#page=1): every virtually free group has property (LR), which
gives the stated conclusion for each finitely generated subgroup.
-/
@[category research solved, question, AMS 20]
theorem kourovka_20_59 :
    ∀ (G : Type) (_ : Group G), Group.FG G → IsVirtuallyFree G →
      ∀ H : Subgroup G, H.FG → IsVirtualRetract H := by
  sorry

/-- Every subgroup is a retract of itself, via the identity homomorphism. -/
@[category test, AMS 20]
theorem isRetractOf_self {G : Type*} [Group G] (H : Subgroup G) : IsRetractOf H H :=
  ⟨le_rfl, MonoidHom.id H, fun _ => rfl⟩

/-- Every finite-index subgroup is a virtual retract. -/
@[category test, AMS 20]
theorem isVirtualRetract_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    (hH : H.FiniteIndex) : IsVirtualRetract H :=
  ⟨H, hH, isRetractOf_self H⟩

/-- Every free group is virtually free. -/
@[category test, AMS 20]
theorem isVirtuallyFree_of_isFreeGroup (G : Type*) [Group G] [IsFreeGroup G] :
    IsVirtuallyFree G :=
  ⟨⊤, inferInstance, IsFreeGroup.ofMulEquiv Subgroup.topEquiv.symm⟩

end Kourovka.«20.59»
