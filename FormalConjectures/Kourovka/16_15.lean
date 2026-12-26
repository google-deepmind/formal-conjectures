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
# Problem 16.15

by V. V. Bludov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.15.
-/

@[expose] public section

namespace Kourovka.«16.15»

/--
The left-normed commutator $[h, g, \ldots, g]$ with $k$ copies of $g$, where
$[x, y] = x^{-1} y^{-1} x y$, as in the Notebook.
-/
def engelCommutator {G : Type*} [Group G] (h g : G) : ℕ → G
  | 0 => h
  | k + 1 => (engelCommutator h g k)⁻¹ * g⁻¹ * engelCommutator h g k * g

/-- An element $g$ is *boundedly Engel* if there is some $k$ such that
$[h, g, \ldots, g] = 1$ with $k$ copies of $g$, for every $h$. -/
def IsBoundedlyEngel {G : Type*} [Group G] (g : G) : Prop :=
  ∃ k : ℕ, ∀ h : G, engelCommutator h g k = 1

/-- The relation $\le$ is a linear order on $G$. -/
def IsLinearOrderRelation {G : Type*} (le : G → G → Prop) : Prop :=
  (∀ a, le a a) ∧ (∀ a b c, le a b → le b c → le a c) ∧
    (∀ a b, le a b → le b a → a = b) ∧ (∀ a b, le a b ∨ le b a)

/-- A group is *right-orderable* if it admits a linear order invariant under right
multiplication. -/
def IsRightOrderable (G : Type*) [Group G] : Prop :=
  ∃ le : G → G → Prop, IsLinearOrderRelation le ∧
    ∀ a b c : G, le a b → le (a * c) (b * c)

/-- A group is *linearly orderable* if it admits a linear order invariant under both left and
right multiplication. -/
def IsLinearlyOrderable (G : Type*) [Group G] : Prop :=
  ∃ le : G → G → Prop, IsLinearOrderRelation le ∧
    (∀ a b c : G, le a b → le (a * c) (b * c)) ∧
    (∀ a b c : G, le a b → le (c * a) (c * b))

/-- (b) Does the set of boundedly Engel elements form a subgroup in every torsion-free group? -/
@[category research open, question, AMS 20]
theorem kourovka_16_15.parts.ii :
    ∀ (G : Type) [Group G], IsMulTorsionFree G →
      ∃ S : Subgroup G, (S : Set G) = {g | IsBoundedlyEngel g} := by
  sorry

/-- (c) Does the set of boundedly Engel elements form a subgroup in every right-ordered group? -/
@[category research open, question, AMS 6 20]
theorem kourovka_16_15.parts.iii :
    ∀ (G : Type) [Group G], IsRightOrderable G →
      ∃ S : Subgroup G, (S : Set G) = {g | IsBoundedlyEngel g} := by
  sorry

/-- (d) Does the set of boundedly Engel elements form a subgroup in every linearly ordered
group? -/
@[category research open, question, AMS 6 20]
theorem kourovka_16_15.parts.iv :
    ∀ (G : Type) [Group G], IsLinearlyOrderable G →
      ∃ S : Subgroup G, (S : Set G) = {g | IsBoundedlyEngel g} := by
  sorry

/-- Every central element is boundedly Engel. -/
@[category test, AMS 20]
theorem isBoundedlyEngel_of_mem_center {G : Type*} [Group G] {g : G}
    (hg : g ∈ Subgroup.center G) : IsBoundedlyEngel g := by
  refine ⟨1, fun h => ?_⟩
  have hc : g * h = h * g := (Subgroup.mem_center_iff.mp hg h).symm
  simp only [engelCommutator]
  calc
    h⁻¹ * g⁻¹ * h * g = h⁻¹ * g⁻¹ * (g * h) := by rw [hc]; group
    _ = 1 := by group

end Kourovka.«16.15»
