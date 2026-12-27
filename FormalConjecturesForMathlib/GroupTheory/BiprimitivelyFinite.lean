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

public import FormalConjecturesUtil.Attributes.Basic
public import Mathlib

/-!
# Biprimitively finite groups

The normalizer quotient and the biprimitive finiteness predicates of Kourovka Problem 6.59,
shared by Problems 6.60 and 6.61.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52).
-/

@[expose] public section

namespace BiprimitivelyFinite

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

/-- Every biprimitively finite group is conjugacy biprimitively finite. -/
@[category test, AMS 20]
theorem IsBiprimitivelyFinite.conjugacy {G : Type*} [Group G]
    (h : IsBiprimitivelyFinite G) : IsConjugacyBiprimitivelyFinite G := by
  intro H hH x y hx hy _
  exact h H hH x y hx hy

end BiprimitivelyFinite
