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
# Problem 14.36

by F. de Giovanni

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.36.
-/

@[expose] public section

namespace Kourovka.«14.36»

/-- A group is a *$T$-group* if every subnormal subgroup is normal. -/
def IsTGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.IsSubnormal → H.Normal

/-- A group is a *$\overline{T}$-group* if every one of its subgroups is a $T$-group. -/
def IsTBarGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, IsTGroup H

/-- A group is *locally graded* if every nontrivial finitely generated subgroup has a nontrivial
finite quotient. -/
def IsLocallyGraded (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → H ≠ ⊥ →
    ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧ N ≠ ⊤

/--
Is it true that every non-periodic locally graded $\overline{T}$-group must be abelian?
-/
@[category research open, question, AMS 20]
theorem kourovka_14_36 :
    ∀ (G : Type) [Group G], ¬ IsMulTorsion G → IsLocallyGraded G → IsTBarGroup G →
      IsMulCommutative G := by
  sorry

/-- Every abelian group is a $\overline{T}$-group. -/
@[category test, AMS 20]
theorem isTBarGroup_of_commGroup (G : Type*) [CommGroup G] : IsTBarGroup G := by
  intro H K _
  infer_instance

end Kourovka.«14.36»
