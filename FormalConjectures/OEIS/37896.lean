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
# Primes of the form $k^4 + 1$

OEIS A037896 lists the prime numbers of the form $k^4 + 1$ for $k \in \mathbb{N}$, starting with
$2, 17, 257, 1297, 65537, \dots$. As a special case of Bunyakovsky's conjecture, it is conjectured
that there are infinitely many such primes.

*References:*
- [A037896](https://oeis.org/A037896)
- [MathOverflow question 470571](https://mathoverflow.net/q/470571)
-/

@[expose] public section

namespace OeisA37896

/-- $p$ is a prime of the form $k^4 + 1$ for some $k \in \mathbb{N}$. -/
def A (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, p = k ^ 4 + 1

/-- The members of the sequence up to the fifth term are exactly its first five terms. -/
@[category API, AMS 11]
theorem enumeration {p : ℕ} (hp : p ≤ 65537) :
    A p ↔ p ∈ ({2, 17, 257, 1297, 65537} : Finset ℕ) := by
  constructor
  · rintro ⟨hprime, k, rfl⟩
    have hb : k ≤ 16 := by
      by_contra h
      have hge : 17 ≤ k := by omega
      have := Nat.pow_le_pow_left hge 4
      omega
    interval_cases k <;> norm_num at *
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, 1, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num⟩
    · exact ⟨by norm_num, 4, by norm_num⟩
    · exact ⟨by norm_num, 6, by norm_num⟩
    · exact ⟨by norm_num, 16, by norm_num⟩

@[category test, AMS 11]
theorem a_1 : A 2 ∧ ({q : ℕ | q < 2 ∧ A q}).ncard = 0 := by
  refine ⟨(enumeration (by norm_num)).2 (by decide), ?_⟩
  have he : {q : ℕ | q < 2 ∧ A q} =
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
theorem a_2 : A 17 ∧ ({q : ℕ | q < 17 ∧ A q}).ncard = 1 := by
  refine ⟨(enumeration (by norm_num)).2 (by decide), ?_⟩
  have he : {q : ℕ | q < 17 ∧ A q} =
      (({2} : Finset ℕ) : Set ℕ) := by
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
theorem a_3 : A 257 ∧ ({q : ℕ | q < 257 ∧ A q}).ncard = 2 := by
  refine ⟨(enumeration (by norm_num)).2 (by decide), ?_⟩
  have he : {q : ℕ | q < 257 ∧ A q} =
      (({2, 17} : Finset ℕ) : Set ℕ) := by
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
theorem a_4 : A 1297 ∧ ({q : ℕ | q < 1297 ∧ A q}).ncard = 3 := by
  refine ⟨(enumeration (by norm_num)).2 (by decide), ?_⟩
  have he : {q : ℕ | q < 1297 ∧ A q} =
      (({2, 17, 257} : Finset ℕ) : Set ℕ) := by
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
theorem a_5 : A 65537 ∧ ({q : ℕ | q < 65537 ∧ A q}).ncard = 4 := by
  refine ⟨(enumeration (by norm_num)).2 (by decide), ?_⟩
  have he : {q : ℕ | q < 65537 ∧ A q} =
      (({2, 17, 257, 1297} : Finset ℕ) : Set ℕ) := by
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
Conjecture: There are infinitely many prime numbers of the form $k^4 + 1$ for $k \in \mathbb{N}$.
This expectation is recorded in [MathOverflow question 470571](https://mathoverflow.net/q/470571).
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {p : ℕ | A p} := by
  sorry

end OeisA37896
