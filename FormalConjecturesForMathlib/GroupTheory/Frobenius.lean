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

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Frobenius groups

Following Kourovka Problem 6.55, a group $A$ is a Frobenius group with kernel $U$ and complement
$H$ when $A$ is the semidirect product of the normal subgroup $U$ and the subgroup $H$,
$H \cap H^g = 1$ for every $g \notin H$, and the nonidentity elements of $U$ are exactly the
elements of $A$ that lie in no conjugate of $H$. The predicate `IsFrobenius` here also requires
the kernel and the complement to be nontrivial.

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problems 6.55 and 18.97.
-/

@[expose] public section

namespace Subgroup

/--
The group $A$ is a Frobenius group with kernel $U$ and complement $H$, in the sense of Kourovka
Problem 6.55: $A$ is the semidirect product of the normal subgroup $U$ and the subgroup $H$,
$H \cap H^g = 1$ for every $g \notin H$, and the nonidentity elements of $U$ are exactly the
elements of $A$ that lie in no conjugate of $H$. Both $U$ and $H$ are required to be nontrivial.
-/
def IsFrobenius {A : Type*} [Group A] (U H : Subgroup A) : Prop :=
  U ≠ ⊥ ∧ H ≠ ⊥ ∧ U.Normal ∧ U ⊓ H = ⊥ ∧ U ⊔ H = ⊤ ∧
    (∀ g : A, g ∉ H → H ⊓ H.map (MulAut.conj g).toMonoidHom = ⊥) ∧
    ∀ g : A, (g ∈ U ∧ g ≠ 1) ↔ ¬ ∃ a : A, g ∈ H.map (MulAut.conj a).toMonoidHom

end Subgroup
