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
# Problem 16.1

by A. Abdollahi, S. Akbari, H. R. Maimani

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.1.
-/

@[expose] public section

namespace Kourovka.«16.1»

/-- The non-commuting graph $\Gamma_G$: its vertices are the non-central elements of $G$, and two
vertices $x$ and $y$ are adjacent when $xy \ne yx$. -/
def nonCommutingGraph (G : Type*) [Group G] :
    SimpleGraph {x : G // x ∉ Subgroup.center G} where
  Adj x y := (x : G) * (y : G) ≠ (y : G) * (x : G)
  symm.symm := fun _ _ h => h.symm

/--
(b) Let $G$ and $H$ be finite non-abelian groups with isomorphic non-commuting graphs.
If $H$ is nilpotent, is $G$ nilpotent?

This is known when $|H| = |G|$ and when $|Z(H)| \ge |Z(G)|$.
-/
@[category research open, question, AMS 5 20]
theorem kourovka_16_1.parts.ii :
    ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
      ¬ IsMulCommutative G → ¬ IsMulCommutative H →
      Nonempty (nonCommutingGraph G ≃g nonCommutingGraph H) →
      Group.IsNilpotent H → Group.IsNilpotent G := by
  sorry

/--
(c) Let $G$ and $H$ be finite non-abelian groups with isomorphic non-commuting graphs.
If $H$ is solvable, is $G$ solvable?
-/
@[category research open, question, AMS 5 20]
theorem kourovka_16_1.parts.iii :
    ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
      ¬ IsMulCommutative G → ¬ IsMulCommutative H →
      Nonempty (nonCommutingGraph G ≃g nonCommutingGraph H) →
      Group.IsSolvable H → Group.IsSolvable G := by
  sorry

/-- Every non-central element of a group is adjacent to some vertex of its non-commuting graph. -/
@[category test, AMS 5 20]
theorem exists_adj_nonCommutingGraph {G : Type*} [Group G]
    (x : {x : G // x ∉ Subgroup.center G}) :
    ∃ y, (nonCommutingGraph G).Adj x y := by
  have hx := x.property
  rw [Subgroup.mem_center_iff] at hx
  push Not at hx
  obtain ⟨y, hy⟩ := hx
  have hyc : y ∉ Subgroup.center G := by
    intro hc
    exact hy (Subgroup.mem_center_iff.mp hc x).symm
  exact ⟨⟨y, hyc⟩, Ne.symm hy⟩

end Kourovka.«16.1»
