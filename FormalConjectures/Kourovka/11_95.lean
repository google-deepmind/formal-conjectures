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
# Problem 11.95

by S. P. Strunkov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.95.
-/

@[expose] public section

namespace Kourovka.«11.95»

/--
Let $G$ be a $p$-group containing an element $a$ of order $p$ such that $\langle a, a^g\rangle$
is finite for every $g \in G$ and the set $C_G(a) \cap a^G$ is finite.
Does $G$ have a non-trivial centre?

Here $a^G$ is the conjugacy class of $a$. The answer is affirmative for $2$-groups.
-/
@[category research open, question, AMS 20]
theorem kourovka_11_95 :
    ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G], IsPGroup p G →
      ∀ a : G, orderOf a = p →
        (∀ g : G, Finite (Subgroup.closure ({a, g⁻¹ * a * g} : Set G))) →
        (↑(Subgroup.centralizer ({a} : Set G)) ∩ {b : G | IsConj a b} : Set G).Finite →
        Subgroup.center G ≠ ⊥ := by
  sorry

/-- The element $a$ itself belongs to the intersection of its centralizer and its conjugacy
class. -/
@[category test, AMS 20]
theorem mem_centralizer_inter_conjugates {G : Type*} [Group G] (a : G) :
    a ∈ (↑(Subgroup.centralizer ({a} : Set G)) ∩ {b : G | IsConj a b} : Set G) := by
  constructor
  · simp [Subgroup.mem_centralizer_iff]
  · exact IsConj.refl a

end Kourovka.«11.95»
