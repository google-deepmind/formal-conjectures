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
# Primes of the form $n^2 + n + 1$

OEIS A002383 lists the primes of the form $n^2 + n + 1$, beginning with
$3, 7, 13, 31, 43, 73, \dots$. Equivalently, these are the primes $p$ for which $4p - 3$ is a
square. It is not known whether there are infinitely many such primes. The same question is a
special case of Bunyakovsky's conjecture.

*References:*
- [A002383](https://oeis.org/A002383)
- [A002384](https://oeis.org/A002384)
-/

@[expose] public section

namespace OeisA2383

/-- $p$ is a prime of the form $n^2 + n + 1$ for some $n \in \mathbb{N}$. -/
def A (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, p = n ^ 2 + n + 1

/-- The increasing sequence of primes satisfying $A$, indexed from $1$. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth A (n - 1)

/-- The members of the sequence up to the fifth term are exactly its first five terms. -/
@[category API, AMS 11]
theorem enumeration {p : ℕ} (hp : p ≤ 43) :
    A p ↔ p ∈ ({3, 7, 13, 31, 43} : Finset ℕ) := by
  constructor
  · rintro ⟨hprime, n, rfl⟩
    have hb : n ≤ 6 := by
      by_contra h
      have hge : 7 ≤ n := by omega
      nlinarith
    interval_cases n <;> norm_num at *
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, 1, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num⟩
    · exact ⟨by norm_num, 3, by norm_num⟩
    · exact ⟨by norm_num, 5, by norm_num⟩
    · exact ⟨by norm_num, 6, by norm_num⟩

@[category test, AMS 11]
theorem a_1 : a 1 = 3 := by
  classical
  have hA : A 3 := (enumeration (by norm_num)).2 (by decide)
  have hc : Nat.count A 3 = 0 := by
    rw [Nat.count_eq_card_filter_range]
    have he : ({x ∈ Finset.range 3 | A x} : Finset ℕ) = {} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hx, hAx⟩
        have hm := (enumeration (p := x) (by omega)).1 hAx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        all_goals omega
      · intro hx
        exact (Finset.notMem_empty x hx).elim
    rw [he]
    decide
  have := Nat.nth_count hA
  rw [hc] at this
  simpa [a] using this

@[category test, AMS 11]
theorem a_2 : a 2 = 7 := by
  classical
  have hA : A 7 := (enumeration (by norm_num)).2 (by decide)
  have hc : Nat.count A 7 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    have he : ({x ∈ Finset.range 7 | A x} : Finset ℕ) = {3} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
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
    rw [he]
    decide
  have := Nat.nth_count hA
  rw [hc] at this
  simpa [a] using this

@[category test, AMS 11]
theorem a_3 : a 3 = 13 := by
  classical
  have hA : A 13 := (enumeration (by norm_num)).2 (by decide)
  have hc : Nat.count A 13 = 2 := by
    rw [Nat.count_eq_card_filter_range]
    have he : ({x ∈ Finset.range 13 | A x} : Finset ℕ) = {3, 7} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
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
    rw [he]
    decide
  have := Nat.nth_count hA
  rw [hc] at this
  simpa [a] using this

@[category test, AMS 11]
theorem a_4 : a 4 = 31 := by
  classical
  have hA : A 31 := (enumeration (by norm_num)).2 (by decide)
  have hc : Nat.count A 31 = 3 := by
    rw [Nat.count_eq_card_filter_range]
    have he : ({x ∈ Finset.range 31 | A x} : Finset ℕ) = {3, 7, 13} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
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
    rw [he]
    decide
  have := Nat.nth_count hA
  rw [hc] at this
  simpa [a] using this

@[category test, AMS 11]
theorem a_5 : a 5 = 43 := by
  classical
  have hA : A 43 := (enumeration (by norm_num)).2 (by decide)
  have hc : Nat.count A 43 = 4 := by
    rw [Nat.count_eq_card_filter_range]
    have he : ({x ∈ Finset.range 43 | A x} : Finset ℕ) = {3, 7, 13, 31} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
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
    rw [he]
    decide
  have := Nat.nth_count hA
  rw [hc] at this
  simpa [a] using this

/--
"It is not known whether there are infinitely many primes of the form $n^2+n+1$."
- [OEIS A002383](https://oeis.org/A002383)
-/
@[category research open, question, AMS 11]
theorem conjecture : Set.Infinite {p : ℕ | A p} := by
  sorry

end OeisA2383
