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
# Problem 21.72

by D. Kielak

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.72.
-/

@[expose] public section

namespace Kourovka.«21.72»

/--
A group is a *Tarski monster* if it is infinite, finitely generated, not cyclic, and all of its proper
nontrivial subgroups are isomorphic to each other.

The printed statement of Problem 21.72 asks for a finitely generated noncyclic group whose proper
nontrivial subgroups are isomorphic to each other, without writing "infinite". Infinitude is
included here because that is the intended reading: without it, the Klein four-group would be a
finitely generated noncyclic group whose three proper nontrivial subgroups are all cyclic of order
two, and normalized counting measure would make it amenable, giving an immediate affirmative
answer to part (b) at exponent two. For part (a), torsion-freeness and noncyclicity already force
the group to be infinite.
-/
def IsTarskiMonster (G : Type*) [Group G] : Prop :=
  Group.FG G ∧ Infinite G ∧ ¬ IsCyclic G ∧
    ∀ H K : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → K ≠ ⊥ → K ≠ ⊤ → Nonempty (H ≃* K)

/--
A group is *amenable* if it admits a finitely additive, left-invariant probability measure
defined on all of its subsets.
-/
def IsAmenableGroup (G : Type*) [Group G] : Prop :=
  ∃ μ : Set G → ℝ, (∀ s, 0 ≤ μ s) ∧ μ Set.univ = 1 ∧
    (∀ s t, Disjoint s t → μ (s ∪ t) = μ s + μ t) ∧
    ∀ (g : G) (s : Set G), μ ((fun x => g * x) '' s) = μ s

/-- A group has prime exponent if there is a prime $p$ with $g^p = 1$ for every element $g$. -/
def HasPrimeExponent (G : Type*) [Group G] : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∀ g : G, g ^ p = 1

/--
Do there exist amenable torsion-free Tarski monsters?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_72_a :
    ∃ (G : Type) (_ : Group G), IsTarskiMonster G ∧ IsMulTorsionFree G ∧ IsAmenableGroup G := by
  sorry

/--
Do there exist amenable Tarski monsters of prime exponent?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_72_b :
    ∃ (G : Type) (_ : Group G), IsTarskiMonster G ∧ HasPrimeExponent G ∧ IsAmenableGroup G := by
  sorry

/-- Every cyclic group fails to be a Tarski monster. -/
@[category test, AMS 20]
theorem not_isTarskiMonster_of_isCyclic {G : Type*} [Group G] [IsCyclic G] :
    ¬ IsTarskiMonster G :=
  fun h => h.2.2.1 inferInstance

/-- The trivial group is not a Tarski monster. -/
@[category test, AMS 20]
theorem not_isTarskiMonster_punit : ¬ IsTarskiMonster PUnit :=
  not_isTarskiMonster_of_isCyclic

/-- A group of prime exponent $p$ satisfies $g^p = 1$ for all $g$, so it is a torsion group. -/
@[category test, AMS 20]
theorem isOfFinOrder_of_hasPrimeExponent {G : Type*} [Group G] (h : HasPrimeExponent G) (g : G) :
    IsOfFinOrder g := by
  obtain ⟨p, hp, hg⟩ := h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, hg g⟩

end Kourovka.«21.72»
