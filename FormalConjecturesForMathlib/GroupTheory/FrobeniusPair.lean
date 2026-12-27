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
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Frobenius pairs of subgroups

Two subgroups $F$ and $H$ of a group $A$ form a Frobenius pair when they generate a Frobenius
group $FH$ with kernel $F$ and complement $H$: both are nontrivial, $F$ is normal in $FH$,
$F \cap H = 1$, and every nontrivial element of $H$ acts fixed-point-freely by conjugation on $F$.

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problems 17.72, 18.66
and 18.67.
-/

@[expose] public section

namespace Subgroup

/--
The subgroups $F$ and $H$ of $A$ generate a Frobenius group $FH$ with kernel $F$ and complement
$H$: both are nontrivial, $F$ is normal in $FH$, $F \cap H = 1$, and every nontrivial element of
$H$ acts fixed-point-freely by conjugation on $F$.
-/
def IsFrobeniusPair {A : Type*} [Group A] (F H : Subgroup A) : Prop :=
  F ≠ ⊥ ∧ H ≠ ⊥ ∧ F ⊓ H = ⊥ ∧ (F.subgroupOf (F ⊔ H)).Normal ∧
    ∀ h ∈ H, h ≠ 1 → ∀ f ∈ F, h * f * h⁻¹ = f → f = 1

end Subgroup
