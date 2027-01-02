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
# Primes of the form $j^2 + (j + 1)^2$

OEIS A027862 lists the prime numbers of the form $j^2 + (j + 1)^2$ (centered square primes),
starting with $5, 13, 41, 61, 113, \dots$. It is an open conjecture (a special case of
Bunyakovsky's conjecture) that there are infinitely many such primes.

*References:*
- [A027862](https://oeis.org/A027862)
- Daniel Shanks, *An analytic criterion for the existence of infinitely many primes of the form
  $\frac{1}{2}(n^2 + 1)$*, Illinois Journal of Mathematics, Vol. 8, No. 3, 1964, pp. 377–379.
-/

@[expose] public section

namespace OeisA27862

/-- $p$ is a prime of the form $j^2 + (j + 1)^2$ for some $j \in \mathbb{N}$. -/
def A (p : ℕ) : Prop :=
  p.Prime ∧ ∃ j : ℕ, p = j ^ 2 + (j + 1) ^ 2

/-- The members of the sequence up to the fifth term are exactly its first five terms. -/
@[category API, AMS 11]
theorem enumeration {p : ℕ} (hp : p ≤ 113) :
    A p ↔ p ∈ ({5, 13, 41, 61, 113} : Finset ℕ) := by
  constructor
  · rintro ⟨hprime, j, rfl⟩
    have hb : j ≤ 7 := by
      by_contra h
      have hge : 8 ≤ j := by omega
      nlinarith
    interval_cases j <;> norm_num at *
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, 1, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num⟩
    · exact ⟨by norm_num, 4, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num⟩
    · exact ⟨by norm_num, 7, by norm_num⟩

@[category test, AMS 11]
theorem a_1 : A 5 ∧ ({q : ℕ | q < 5 ∧ A q}).ncard = 0 := by
  refine ⟨(enumeration (by norm_num)).2 (by decide), ?_⟩
  have he : {q : ℕ | q < 5 ∧ A q} =
      (({} : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨hx, hAx⟩
      have hm := (enumeration (p := x) (by omega)).1 hAx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      all_goals omega
    · intro hx
      exact (Finset.notMem_empty x hx).elim
  rw [he, Set.ncard_coe_finset]
  decide

@[category test, AMS 11]
theorem a_2 : A 13 ∧ ({q : ℕ | q < 13 ∧ A q}).ncard = 1 := by
  refine ⟨(enumeration (by norm_num)).2 (by decide), ?_⟩
  have he : {q : ℕ | q < 13 ∧ A q} =
      (({5} : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨hx, hAx⟩
      have hm := (enumeration (p := x) (by omega)).1 hAx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      all_goals first | (exfalso; omega) | decide
    · intro hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact ⟨by norm_num, (enumeration (by norm_num)).2 (by decide)⟩
  rw [he, Set.ncard_coe_finset]
  decide

@[category test, AMS 11]
theorem a_3 : A 41 ∧ ({q : ℕ | q < 41 ∧ A q}).ncard = 2 := by
  refine ⟨(enumeration (by norm_num)).2 (by decide), ?_⟩
  have he : {q : ℕ | q < 41 ∧ A q} =
      (({5, 13} : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨hx, hAx⟩
      have hm := (enumeration (p := x) (by omega)).1 hAx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      all_goals first | (exfalso; omega) | decide
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals exact ⟨by norm_num, (enumeration (by norm_num)).2 (by decide)⟩
  rw [he, Set.ncard_coe_finset]
  decide

@[category test, AMS 11]
theorem a_4 : A 61 ∧ ({q : ℕ | q < 61 ∧ A q}).ncard = 3 := by
  refine ⟨(enumeration (by norm_num)).2 (by decide), ?_⟩
  have he : {q : ℕ | q < 61 ∧ A q} =
      (({5, 13, 41} : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨hx, hAx⟩
      have hm := (enumeration (p := x) (by omega)).1 hAx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      all_goals first | (exfalso; omega) | decide
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      all_goals exact ⟨by norm_num, (enumeration (by norm_num)).2 (by decide)⟩
  rw [he, Set.ncard_coe_finset]
  decide

@[category test, AMS 11]
theorem a_5 : A 113 ∧ ({q : ℕ | q < 113 ∧ A q}).ncard = 4 := by
  refine ⟨(enumeration (by norm_num)).2 (by decide), ?_⟩
  have he : {q : ℕ | q < 113 ∧ A q} =
      (({5, 13, 41, 61} : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨hx, hAx⟩
      have hm := (enumeration (p := x) (by omega)).1 hAx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      all_goals first | (exfalso; omega) | decide
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      all_goals exact ⟨by norm_num, (enumeration (by norm_num)).2 (by decide)⟩
  rw [he, Set.ncard_coe_finset]
  decide

/--
Conjecture: There are infinitely many prime numbers of the form $j^2 + (j + 1)^2$ for
$j \in \mathbb{N}$.
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {p : ℕ | A p} := by
  sorry

end OeisA27862
