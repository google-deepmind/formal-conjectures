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
# Problem 18.97

by N. M. Suchkov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.97.
-/

@[expose] public section

open Subgroup

namespace Kourovka.«18.97»

/--
A permutation group $G$ on $X$ is a *Zassenhaus group* if it is two-transitive and the pointwise
stabilizer of any three distinct points is trivial.
-/
def IsZassenhaus {X : Type*} (G : Subgroup (Equiv.Perm X)) : Prop :=
  MulAction.IsMultiplyPretransitive G X 2 ∧
    ∀ x y z : X, x ≠ y → x ≠ z → y ≠ z →
      ∀ g : G, g • x = x → g • y = y → g • z = z → g = 1

/--
Let $G$ be a periodic Zassenhaus group. Suppose that the stabilizer of a point is a Frobenius
group with locally finite kernel $U$ containing an involution. Is $U$ a $2$-group?

This was proved for finite groups by Feit.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_97 :
    ∀ (X : Type) (G : Subgroup (Equiv.Perm X)), IsMulTorsion G → IsZassenhaus G →
      ∀ (x : X) (U H : Subgroup (MulAction.stabilizer G x)),
        IsFrobenius U H → IsLocallyFiniteGroup U → (∃ u : U, orderOf u = 2) →
          IsPGroup 2 U := by
  sorry

/-- Every finite group is locally finite. -/
@[category test, AMS 20]
theorem isLocallyFiniteGroup_of_finite (A : Type*) [Group A] [Finite A] :
    IsLocallyFiniteGroup A := by
  intro s _
  infer_instance

end Kourovka.«18.97»
