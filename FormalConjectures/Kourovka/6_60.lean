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
# Problem 6.60

by V. P. Shunkov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 6.60.
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 6.59, for the definitions
  of biprimitively finite groups.
-/

@[expose] public section

namespace Kourovka.«6.60»

/-- The quotient $N_G(H)/H$ of the normalizer of $H$ by $H$. -/
abbrev NormalizerQuotient {G : Type*} [Group G] (H : Subgroup G) :=
  Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G))

/-- Following Problem 6.59, $G$ is *biprimitively finite* if, for every finite subgroup $H$,
any two elements of prime order in $N_G(H)/H$ generate a finite subgroup. -/
def IsBiprimitivelyFinite (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, Finite H →
    ∀ x y : NormalizerQuotient H,
      (orderOf x).Prime → (orderOf y).Prime →
        Finite (Subgroup.closure ({x, y} : Set (NormalizerQuotient H)))

/-- Following Problem 6.59, $G$ is *conjugacy biprimitively finite* if, for every finite
subgroup $H$, any two conjugate elements of prime order in $N_G(H)/H$ generate a finite
subgroup. -/
def IsConjugacyBiprimitivelyFinite (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, Finite H →
    ∀ x y : NormalizerQuotient H,
      (orderOf x).Prime → (orderOf y).Prime → IsConj x y →
        Finite (Subgroup.closure ({x, y} : Set (NormalizerQuotient H)))

/--
Do there exist infinite finitely generated simple periodic biprimitively finite groups which
contain both involutions and non-trivial elements of odd order?
-/
@[category research open, question, AMS 20]
theorem kourovka_6_60 :
    ∃ (G : Type) (_ : Group G),
      Infinite G ∧ Group.FG G ∧ IsSimpleGroup G ∧ IsMulTorsion G ∧
        IsBiprimitivelyFinite G ∧
        (∃ x : G, orderOf x = 2) ∧ (∃ y : G, y ≠ 1 ∧ Odd (orderOf y)) := by
  sorry

/--
Do there exist infinite finitely generated simple periodic conjugacy biprimitively finite groups
which contain both involutions and non-trivial elements of odd order?
-/
@[category research open, question, AMS 20]
theorem kourovka_6_60.variants.conjugacy :
    ∃ (G : Type) (_ : Group G),
      Infinite G ∧ Group.FG G ∧ IsSimpleGroup G ∧ IsMulTorsion G ∧
        IsConjugacyBiprimitivelyFinite G ∧
        (∃ x : G, orderOf x = 2) ∧ (∃ y : G, y ≠ 1 ∧ Odd (orderOf y)) := by
  sorry

/-- Every biprimitively finite group is conjugacy biprimitively finite. -/
@[category test, AMS 20]
theorem IsBiprimitivelyFinite.conjugacy {G : Type*} [Group G]
    (h : IsBiprimitivelyFinite G) : IsConjugacyBiprimitivelyFinite G := by
  intro H hH x y hx hy _
  exact h H hH x y hx hy

end Kourovka.«6.60»
