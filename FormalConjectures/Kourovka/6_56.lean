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
# Problem 6.56

by V. P. Shunkov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 6.56.
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 6.55, for the definition
  of a Frobenius group.
-/

@[expose] public section

namespace Kourovka.«6.56»

/-- Following Problem 6.55, $G$ is a *Frobenius group* with kernel $F$ and complement $H$ if
$G = F \rtimes H$, $H \cap H^g = 1$ for every $g \in G \setminus H$, and
$F \setminus \{1\} = G \setminus \bigcup_{g \in G} H^g$. -/
def IsFrobenius {G : Type*} [Group G] (F H : Subgroup G) : Prop :=
  F.Normal ∧ F.IsComplement' H ∧
    (∀ g : G, g ∉ H → H ⊓ H.map (MulAut.conj g).toMonoidHom = ⊥) ∧
    Set.diff (F : Set G) {1} = (⋃ g : G, (H.map (MulAut.conj g).toMonoidHom : Set G))ᶜ

/-- A group is *locally finite* if every finite set of elements generates a finite subgroup. -/
def IsLocallyFiniteGroup (G : Type*) [Group G] : Prop :=
  ∀ S : Set G, S.Finite → Finite (Subgroup.closure S)

/-- A group is *binary finite* if any two elements generate a finite subgroup. -/
def IsBinaryFinite (G : Type*) [Group G] : Prop :=
  ∀ x y : G, Finite (Subgroup.closure ({x, y} : Set G))

/--
(a) Let $G = F \cdot \langle a \rangle$ be a Frobenius group with complement $\langle a \rangle$
of prime order. Is $G$ locally finite if it is binary finite?
-/
@[category research open, question, AMS 20]
theorem kourovka_6_56 :
    ∀ (G : Type) [Group G] (F : Subgroup G) (a : G),
      IsFrobenius F (Subgroup.zpowers a) → (orderOf a).Prime →
        IsBinaryFinite G → IsLocallyFiniteGroup G := by
  sorry

/--
(b) Let $G = F \cdot \langle a \rangle$ be a Frobenius group with complement $\langle a \rangle$
of prime order. Is the kernel $F$ locally finite if the groups $\langle a, a^g \rangle$ are finite
for all $g \in G$?
-/
@[category research open, question, AMS 20]
theorem kourovka_6_56.variants.b :
    ∀ (G : Type) [Group G] (F : Subgroup G) (a : G),
      IsFrobenius F (Subgroup.zpowers a) → (orderOf a).Prime →
        (∀ g : G, Finite (Subgroup.closure ({a, g⁻¹ * a * g} : Set G))) →
          IsLocallyFiniteGroup F := by
  sorry

/-- Every locally finite group is binary finite. -/
@[category test, AMS 20]
theorem IsLocallyFiniteGroup.isBinaryFinite {G : Type*} [Group G]
    (h : IsLocallyFiniteGroup G) : IsBinaryFinite G := by
  intro x y
  exact h _ ((Set.finite_singleton y).insert x)

end Kourovka.«6.56»
