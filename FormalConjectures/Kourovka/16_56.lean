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
# Problem 16.56

by V. D. Mazurov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.56.

The spectrum $\omega(G)$ of a group $G$ is the set of orders of elements of $G$.
-/

@[expose] public section

namespace Kourovka.«16.56»

/-- The spectrum $\omega(G)$ of a group $G$: the set of orders of its elements. -/
noncomputable def spectrum (G : Type) [Group G] : Set ℕ :=
  Set.range (orderOf : G → ℕ)

/--
Suppose that $\omega(G) = \{1, 2, 3, 4, 5, 6\}$. Is $G$ locally finite?

A group is locally finite if every finitely generated subgroup is finite.

This was answered affirmatively by Lytkina, Mazurov, Mamontov, and Jabara, [Groups Whose Element
Orders Do Not Exceed 6 (2014)](https://doi.org/10.1007/s10469-014-9297-2): a periodic group whose
element orders are at most $6$ is locally finite or has exponent $5$, and the spectrum here contains
$6$.
-/
@[category research solved, question, AMS 20]
theorem kourovka_16_56 :
    ∀ (G : Type) (_ : Group G), spectrum G = {1, 2, 3, 4, 5, 6} →
      ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)) := by
  sorry

/-- A finite group is locally finite. -/
@[category test, AMS 20]
theorem finite_locallyFinite (G : Type) [Group G] [Finite G] (s : Finset G) :
    Finite (Subgroup.closure (s : Set G)) :=
  inferInstance

/-- Every element of $S_3$ has order $1$, $2$ or $3$. -/
@[category API, AMS 20]
theorem orderOf_perm_three (g : Equiv.Perm (Fin 3)) :
    orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 := by
  have h23 : g ^ 2 = 1 ∨ g ^ 3 = 1 := by revert g; decide
  rcases h23 with h2 | h3
  · have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hdvd : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one h3
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- The spectrum of the symmetric group $S_3$ is $\{1, 2, 3\}$. -/
@[category test, AMS 20]
theorem spectrum_perm_three : spectrum (Equiv.Perm (Fin 3)) = {1, 2, 3} := by
  ext n
  simp only [spectrum, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact orderOf_perm_three g
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, orderOf_one⟩
    · refine ⟨Equiv.swap 0 1, orderOf_eq_prime ?_ ?_⟩
      · decide
      · decide
    · refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, orderOf_eq_prime ?_ ?_⟩
      · decide
      · decide

end Kourovka.«16.56»
