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
# Residually finite $p$-groups with restricted subgroups

Kourovka Notebook Problem 12.43 asks whether there exists an infinite finitely generated
residually finite $p$-group in which every subgroup is finite or of finite index. A group is
residually finite if the intersection of its finite-index normal subgroups is trivial. A
$p$-group is a group in which every element has order a power of $p$.

Ershov and Jaikin-Zapirain constructed, for every prime $p$, an infinite finitely generated
residually finite $p$-group in which every finitely generated subgroup is finite or of finite
index. They also recorded that no such group of exponent $2$ can satisfy the stronger condition
that every subgroup is finite or of finite index. The existence question for the stronger
condition remains open.

*References:*
- [Kou] E. I. Khukhro and V. D. Mazurov, eds., *The Kourovka Notebook*, 21st ed., 2026.
  arXiv:1401.0300v52. Problem 12.43.
- [EJZ13] M. Ershov and A. Jaikin-Zapirain, *Groups of positive weighted deficiency and their
  applications*, J. Reine Angew. Math. **677** (2013), 71–134. arXiv:1007.1489.
- [SW96] H. Smith and J. Wiegold, *Locally graded groups with all subgroups normal-by-finite*,
  J. Austral. Math. Soc. Ser. A **60** (1996), 222–227.
-/

@[expose] public section

namespace ResiduallyFinitePGroupSubgroups

/-- Every subgroup of $G$ is finite or of finite index. -/
def EverySubgroupFiniteOrFiniteIndex (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, Finite H ∨ H.FiniteIndex

/-- Every subgroup of a finite group is finite. -/
@[category test, AMS 20]
theorem everySubgroupFiniteOrFiniteIndex_of_finite (G : Type*) [Group G] [Finite G] :
    EverySubgroupFiniteOrFiniteIndex G :=
  fun _ => Or.inl inferInstance

/-- Every finite group is residually finite. -/
@[category test, AMS 20]
theorem residuallyFinite_of_finite (G : Type*) [Group G] [Finite G] :
    Group.ResiduallyFinite G :=
  inferInstance

/-- Every finite group is finitely generated. -/
@[category test, AMS 20]
theorem fg_of_finite (G : Type*) [Group G] [Finite G] : Group.FG G :=
  inferInstance

/-- The cyclic group of prime order $p$ is a $p$-group. -/
@[category test, AMS 20]
theorem isPGroup_multiplicative_zmod (p : ℕ) (hp : p.Prime) :
    IsPGroup p (Multiplicative (ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact IsPGroup.of_card_dvd_pow (n := 1) (by simp)

/-- The whole group has finite index in itself. -/
@[category test, AMS 20]
theorem top_finiteIndex (G : Type*) [Group G] : (⊤ : Subgroup G).FiniteIndex :=
  inferInstance

/--
Kourovka Notebook Problem 12.43. Does there exist an infinite finitely generated residually
finite $p$-group such that each subgroup is either finite or of finite index?
-/
@[category research open, question, AMS 20]
theorem kourovka_12_43 :
    ∃ (p : ℕ) (_ : p.Prime) (G : Type) (_ : Group G),
      Infinite G ∧ Group.FG G ∧ Group.ResiduallyFinite G ∧ IsPGroup p G ∧
        EverySubgroupFiniteOrFiniteIndex G := by
  sorry

end ResiduallyFinitePGroupSubgroups
