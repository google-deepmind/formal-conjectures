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
# Problem 16.88

by V. Tolstykh

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.88.
- G. M. Bergman, *Generating infinite symmetric groups*, Bull. London Math. Soc. **38**
  (2006), 429–440.
-/

@[expose] public section

namespace Kourovka.«16.88»

/-- A group $G$ has *finite width* if for every generating set $X$ there is a bound $n$ such that
every element of $G$ is a product of at most $n$ elements of $X \cup X^{-1}$. The bound may depend
on $X$. -/
def HasFiniteWidth (G : Type*) [Group G] : Prop :=
  ∀ X : Set G, Subgroup.closure X = ⊤ →
    ∃ n : ℕ, ∀ g : G, ∃ l : List G,
      l.length ≤ n ∧ (∀ x ∈ l, x ∈ X ∨ x⁻¹ ∈ X) ∧ l.prod = g

/--
Does there exist a countably infinite group of finite width?

The known infinite groups of finite width, such as infinite symmetric groups and
infinite-dimensional general linear groups, are uncountable.
-/
@[category research open, question, AMS 20]
theorem kourovka_16_88 :
    ∃ (G : Type) (_ : Group G), Countable G ∧ Infinite G ∧ HasFiniteWidth G := by
  sorry

/-- Every finite group has finite width. -/
@[category test, AMS 20]
theorem hasFiniteWidth_of_finite (G : Type*) [Group G] [Finite G] : HasFiniteWidth G := by
  intro X hX
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hword : ∀ g : G, ∃ n : ℕ, ∃ l : List G,
      l.length ≤ n ∧ (∀ x ∈ l, x ∈ X ∨ x⁻¹ ∈ X) ∧ l.prod = g := by
    intro g
    have hg : g ∈ (Subgroup.closure X).toSubmonoid := by
      rw [hX]
      trivial
    rw [Subgroup.closure_toSubmonoid] at hg
    obtain ⟨l, hl, hprod⟩ := Submonoid.exists_list_of_mem_closure hg
    refine ⟨l.length, l, le_rfl, fun x hx => ?_, hprod⟩
    simpa [Set.mem_union, Set.mem_inv] using hl x hx
  choose f hf using hword
  refine ⟨Finset.univ.sup f, fun g => ?_⟩
  obtain ⟨l, hlen, hl, hprod⟩ := hf g
  exact ⟨l, hlen.trans (Finset.le_sup (Finset.mem_univ g)), hl, hprod⟩

end Kourovka.«16.88»
