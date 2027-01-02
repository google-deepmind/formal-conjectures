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
# Problem 18.100

by N. Trabelsi

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.100.
-/

@[expose] public section

namespace Kourovka.«18.100»

/-- A class of groups. -/
abbrev GroupClass := (G : Type) → [Group G] → Prop

/-- The product $XY$ of two classes of groups: a group is in $XY$ if it has a normal subgroup
in $X$ whose quotient is in $Y$. -/
def classProduct (X Y : GroupClass) : GroupClass := fun G _ =>
  ∃ (N : Subgroup G) (_ : N.Normal), X N ∧ Y (G ⧸ N)

/-- The class $\mathfrak{F}$ of finite groups. -/
def finiteGroups : GroupClass := fun G _ => Finite G

/-- The class $\mathfrak{E}_m$ of groups of exponent dividing $m$. -/
def exponentDividing (m : ℕ) : GroupClass := fun G _ => ∀ g : G, g ^ m = 1

/-- The class $\mathfrak{E}$ of groups of finite exponent. -/
def finiteExponent : GroupClass := fun G _ => ∃ m : ℕ, 0 < m ∧ ∀ g : G, g ^ m = 1

/-- The class $\mathfrak{N}$ of nilpotent groups. -/
def nilpotentGroups : GroupClass := fun G _ => Group.IsNilpotent G

/-- The class $\mathfrak{P}$ of polycyclic groups: groups with a finite subnormal series whose
factors are cyclic. -/
def polycyclicGroups : GroupClass := fun G _ =>
  ∃ (n : ℕ) (S : Fin (n + 1) → Subgroup G),
    S 0 = ⊥ ∧ S (Fin.last n) = ⊤ ∧
      ∀ i : Fin n, S i.castSucc ≤ S i.succ ∧
        ∃ _ : ((S i.castSucc).subgroupOf (S i.succ)).Normal,
          IsCyclic ((S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))

/--
The class $(X, \infty)^*$ consists of the groups in which every infinite subset contains two
distinct elements $x$ and $y$ such that $\langle x, x^y \rangle \in X$, where
$x^y = y^{-1} x y$.
-/
def infiniteSubsetClass (X : GroupClass) : GroupClass := fun G _ =>
  ∀ T : Set G, T.Infinite → ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧
    X (Subgroup.closure ({x, y⁻¹ * x * y} : Set G))

/-- A group is soluble-by-finite if it has a normal soluble subgroup of finite index. -/
def IsSolubleByFinite (G : Type) [Group G] : Prop :=
  classProduct (fun H _ => Group.IsSolvable H) finiteGroups G

/--
a) Let $G$ be a finitely generated soluble-by-finite group in
$(\mathfrak{E}\mathfrak{N}, \infty)^*$. Is $G$ in $\mathfrak{E}\mathfrak{N}$?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_100.parts.i :
    ∀ (G : Type) (_ : Group G), Group.FG G → IsSolubleByFinite G →
      infiniteSubsetClass (classProduct finiteExponent nilpotentGroups) G →
        classProduct finiteExponent nilpotentGroups G := by
  sorry

/--
b) Let $m$ be a positive integer and let $G$ be a finitely generated soluble-by-finite group in
$(\mathfrak{E}_m\mathfrak{N}, \infty)^*$. Is $G$ in
$\mathfrak{E}_m(\mathfrak{F}\mathfrak{N})$?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_100.parts.ii :
    ∀ m : ℕ, 0 < m → ∀ (G : Type) (_ : Group G), Group.FG G → IsSolubleByFinite G →
      infiniteSubsetClass (classProduct (exponentDividing m) nilpotentGroups) G →
        classProduct (exponentDividing m) (classProduct finiteGroups nilpotentGroups) G := by
  sorry

/--
c) Let $G$ be a finitely generated soluble-by-finite group in
$(\mathfrak{N}(\mathfrak{P}\mathfrak{F}), \infty)^*$. Is $G$ in
$\mathfrak{N}(\mathfrak{P}\mathfrak{F})$?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_100.parts.iii :
    ∀ (G : Type) (_ : Group G), Group.FG G → IsSolubleByFinite G →
      infiniteSubsetClass
        (classProduct nilpotentGroups (classProduct polycyclicGroups finiteGroups)) G →
        classProduct nilpotentGroups (classProduct polycyclicGroups finiteGroups) G := by
  sorry

/-- Every finite group belongs to $(X, \infty)^*$, for every class $X$. -/
@[category test, AMS 20]
theorem infiniteSubsetClass_of_finite (X : GroupClass) (G : Type) [Group G] [Finite G] :
    infiniteSubsetClass X G := by
  intro T hT
  exact (hT (Set.toFinite T)).elim

end Kourovka.«18.100»
