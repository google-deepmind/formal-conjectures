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
# Star primes

A *star number* is a centered dodecagonal number, of the form $6n(n - 1) + 1$. A *star prime* is
a star number that is prime. OEIS A083577 lists the star primes, beginning with
$13, 37, 73, 181, 337, \dots$. It is an open question whether there are infinitely many star
primes. This would follow from Bunyakovsky's conjecture.

*References:*
- [A083577](https://oeis.org/A083577)
- [Wikipedia](https://en.wikipedia.org/wiki/Star_number)
-/

@[expose] public section

namespace OeisA83577

/-- $p$ is a star prime if $p$ is prime and $p = 6n(n - 1) + 1$ for some $n$. -/
def IsStarPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, p = 6 * n * (n - 1) + 1

/-- The members of the sequence up to the fifth term are exactly its first five terms. -/
@[category API, AMS 11]
theorem enumeration {p : ℕ} (hp : p ≤ 337) :
    IsStarPrime p ↔ p ∈ ({13, 37, 73, 181, 337} : Finset ℕ) := by
  constructor
  · rintro ⟨hprime, n, rfl⟩
    have hb : n ≤ 8 := by
      by_contra h
      have hge : 9 ≤ n := by omega
      have hsub : 8 ≤ n - 1 := by omega
      have := Nat.mul_le_mul hge hsub
      nlinarith
    interval_cases n <;> norm_num at *
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, 2, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num⟩
    · exact ⟨by norm_num, 4, by norm_num⟩
    · exact ⟨by norm_num, 6, by norm_num⟩
    · exact ⟨by norm_num, 8, by norm_num⟩

@[category test, AMS 11]
theorem a_1 : IsStarPrime 13 ∧ ({q : ℕ | q < 13 ∧ IsStarPrime q}).ncard = 0 := by
  refine ⟨(enumeration (by norm_num)).2 (by decide), ?_⟩
  have he : {q : ℕ | q < 13 ∧ IsStarPrime q} =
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
theorem a_2 : IsStarPrime 37 ∧ ({q : ℕ | q < 37 ∧ IsStarPrime q}).ncard = 1 := by
  refine ⟨(enumeration (by norm_num)).2 (by decide), ?_⟩
  have he : {q : ℕ | q < 37 ∧ IsStarPrime q} =
      (({13} : Finset ℕ) : Set ℕ) := by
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
theorem a_3 : IsStarPrime 73 ∧ ({q : ℕ | q < 73 ∧ IsStarPrime q}).ncard = 2 := by
  refine ⟨(enumeration (by norm_num)).2 (by decide), ?_⟩
  have he : {q : ℕ | q < 73 ∧ IsStarPrime q} =
      (({13, 37} : Finset ℕ) : Set ℕ) := by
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
theorem a_4 : IsStarPrime 181 ∧ ({q : ℕ | q < 181 ∧ IsStarPrime q}).ncard = 3 := by
  refine ⟨(enumeration (by norm_num)).2 (by decide), ?_⟩
  have he : {q : ℕ | q < 181 ∧ IsStarPrime q} =
      (({13, 37, 73} : Finset ℕ) : Set ℕ) := by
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
theorem a_5 : IsStarPrime 337 ∧ ({q : ℕ | q < 337 ∧ IsStarPrime q}).ncard = 4 := by
  refine ⟨(enumeration (by norm_num)).2 (by decide), ?_⟩
  have he : {q : ℕ | q < 337 ∧ IsStarPrime q} =
      (({13, 37, 73, 181} : Finset ℕ) : Set ℕ) := by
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
The infinitude conjecture for [OEIS A083577](https://oeis.org/A083577): there are infinitely
many star primes.
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {p : ℕ | IsStarPrime p} := by
  sorry

end OeisA83577
