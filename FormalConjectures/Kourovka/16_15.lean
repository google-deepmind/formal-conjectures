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

/-- An element $g$ is *boundedly Engel* if there is some $k$ such that
$[h, g, \ldots, g] = 1$ with $k$ copies of $g$, for every $h$. -/
def IsBoundedlyEngel {G : Type*} [Group G] (g : G) : Prop :=
  ∃ k : ℕ, ∀ h : G, engelCommutator h g k = 1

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
