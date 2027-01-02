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
# Problem 13.64

by W. J. Shi

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.64.
- W. J. Shi, *Quantitative characterization of finite simple groups: a complement*,
  Int. J. Group Theory, 14, no. 4 (2025), 181–222, Problem 2.21.
-/

@[expose] public section

namespace Kourovka.«13.64»

/-- The *spectrum* $\pi_e(G)$ of a group $G$ is the set of orders of its elements.
In Mathlib, an element of infinite order has order $0$. -/
noncomputable def spectrum (G : Type*) [Group G] : Set ℕ :=
  Set.range (orderOf : G → ℕ)

/-- A group $G$ is an *$OC_n$-group* if its spectrum is $\{1, 2, \ldots, n\}$. -/
def IsOCGroup (n : ℕ) (G : Type*) [Group G] : Prop :=
  spectrum G = Set.Icc 1 n

/-- A group is *locally finite* if every finitely generated subgroup is finite. -/
def IsLocallyFiniteGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Finite H

/-- Is every $OC_n$-group locally finite? -/
@[category research open, question, AMS 20]
theorem kourovka_13_64.parts.i :
    ∀ (n : ℕ) (G : Type) [Group G], IsOCGroup n G → IsLocallyFiniteGroup G := by
  sorry

/--
Does there exist an infinite $OC_n$-group for some $n \ge 7$?

Every $OC_7$-group is isomorphic to $A_7$ (Problem 19.80 in the archive), so this question is
read as asking whether an infinite example exists for at least one $n \ge 7$. -/
@[category research open, question, AMS 20]
theorem kourovka_13_64.parts.ii :
    ∃ n : ℕ, 7 ≤ n ∧ ∃ (G : Type) (_ : Group G), Infinite G ∧ IsOCGroup n G := by
  sorry

/-- Every $OC_n$-group is periodic. -/
@[category test, AMS 20]
theorem IsOCGroup.isMulTorsion {n : ℕ} {G : Type*} [Group G] (h : IsOCGroup n G) :
    IsMulTorsion G := by
  intro g
  have hg : orderOf g ∈ Set.Icc 1 n := by
    rw [← h]
    exact ⟨g, rfl⟩
  have hpos : 0 < orderOf g := hg.1
  exact orderOf_pos_iff.mp hpos

end Kourovka.«13.64»
