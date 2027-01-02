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
# Problem 18.55

by G. Cutolo

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.55.
-/

@[expose] public section

namespace Kourovka.«18.55»

/-- A group is the union of the conjugates of an abelian proper subgroup. -/
def IsUnionOfConjugatesOfAbelian (G : Type*) [Group G] : Prop :=
  ∃ A : Subgroup G, A ≠ ⊤ ∧ IsMulCommutative A ∧
    (⋃ g : G, (A.map (MulAut.conj g).toMonoidHom : Set G)) = Set.univ

/--
Can a locally finite $p$-group $G$ of finite exponent be the union of conjugates of an abelian
proper subgroup?

A group is locally finite if every finitely generated subgroup is finite. The exponent of a group
is nonzero exactly when the group has finite exponent. The prime $p$ is not fixed in advance.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_55.parts.i :
    ∃ (p : ℕ) (G : Type) (_ : Group G), p.Prime ∧ IsPGroup p G ∧
        (∀ H : Subgroup G, H.FG → Finite H) ∧
        Monoid.exponent G ≠ 0 ∧ IsUnionOfConjugatesOfAbelian G := by
  sorry

/--
Can a locally finite $p$-group $G$ of exponent $p$ be the union of conjugates of an abelian
proper subgroup?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_55.parts.ii :
    ∃ (p : ℕ) (G : Type) (_ : Group G), p.Prime ∧ IsPGroup p G ∧
        (∀ H : Subgroup G, H.FG → Finite H) ∧
        Monoid.exponent G = p ∧ IsUnionOfConjugatesOfAbelian G := by
  sorry

end Kourovka.«18.55»
