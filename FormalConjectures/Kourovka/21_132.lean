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
# Kourovka Notebook Problem 21.132

by A. V. Timofeenko

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.132.

- [Ti13] A. V. Timofeenko, *On Golod's construction*, Discrete Math. Appl. 23, no. 5–6 (2013),
  491–501.
-/

@[expose] public section

namespace Kourovka.«21.132»

/-- A group $G$ is *residually finite* if for every non-identity element $g in G$, there exists
a normal subgroup $N 	rianglelefteq G$ of finite index with $g 
otin N$. -/
def IsResiduallyFinite (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ Finite (G ⧸ N) ∧ g ∉ N

/--
Based on the development of E. S. Golod's construction, for each prime number $p$, construct a
finitely generated residually finite $p$-group with a non-trivial finite centre.

Such groups with infinite and trivial centres are known (see Kourovka 9.76 and Archive 11.101).
-/
@[category research open, AMS 20]
theorem kourovka_21_132 :
    ∀ p : ℕ, p.Prime →
      ∃ (G : Type) (_ : Group G),
        Group.FG G ∧ IsResiduallyFinite G ∧ IsPGroup p G ∧
          Nontrivial (Subgroup.center G) ∧ Finite (Subgroup.center G) := by
  sorry

end Kourovka.«21.132»
