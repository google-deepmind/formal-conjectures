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
# Primes of the form $p^2 + b^4$ with $p$ prime

OEIS A262340 lists the primes of the form $q^2 + b^4$ where $q$ is prime, beginning with
$5, 41, 137, 281, 617, \dots$. It is the intersection of the primes of the form $q^2 + k^2$ with
$q$ prime and the Friedlander--Iwaniec primes of the form $a^2 + b^4$. It is not known whether
there are infinitely many such primes.

*References:*
- [A262340](https://oeis.org/A262340)
- [A028916](https://oeis.org/A028916)
-/

@[expose] public section

namespace OeisA262340

/-- A prime of the form $q^2 + b^4$ with $q$ prime. -/
def A (n : ℕ) : Prop :=
  n.Prime ∧ ∃ q b : ℕ, q.Prime ∧ n = q ^ 2 + b ^ 4

/-- The increasing sequence of primes satisfying $A$, indexed from $1$. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth A (n - 1)

/-- The bounded pairs of parameters yield only the first five terms up to $617$. -/
@[category API, AMS 11]
theorem bounded :
    ∀ q ∈ Finset.range 25, ∀ b ∈ Finset.range 5,
      q ^ 2 + b ^ 4 ≤ 617 → (q ^ 2 + b ^ 4).Prime → q.Prime →
        q ^ 2 + b ^ 4 ∈ ({5, 41, 137, 281, 617} : Finset ℕ) := by
  decide +kernel

/-- The members of the sequence up to the fifth term are exactly its first five terms. -/
@[category API, AMS 11]
theorem enumeration {n : ℕ} (hn : n ≤ 617) :
    A n ↔ n ∈ ({5, 41, 137, 281, 617} : Finset ℕ) := by
  constructor
  · rintro ⟨hprime, q, b, hq, rfl⟩
    have hqb : q < 25 := by
      by_contra h
      have : 25 ≤ q := by omega
      have := Nat.pow_le_pow_left this 2
      omega
    have hbb : b < 5 := by
      by_contra h
      have : 5 ≤ b := by omega
      have := Nat.pow_le_pow_left this 4
      omega
    exact bounded q (Finset.mem_range.2 hqb) b (Finset.mem_range.2 hbb) hn hprime hq
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, 2, 1, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, 2, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 11, 2, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 5, 4, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 19, 4, by norm_num, by norm_num⟩

/-- Compute an indexed term from the number of preceding members. -/
@[category API, AMS 11]
theorem term_of_count {k n : ℕ} (hn : n ≤ 617)
    (hmem : n ∈ ({5, 41, 137, 281, 617} : Finset ℕ))
    (hc : (({5, 41, 137, 281, 617} : Finset ℕ).filter (· < n)).card = k - 1) :
    a k = n := by
  classical
  have hA : A n := (enumeration hn).2 hmem
  have hcount : Nat.count A n = k - 1 := by
    rw [Nat.count_eq_card_filter_range, ← hc]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx, hAx⟩
      exact ⟨(enumeration (by omega)).1 hAx, hx⟩
    · rintro ⟨hx, hlt⟩
      exact ⟨hlt, (enumeration (by omega)).2 hx⟩
  have := Nat.nth_count hA
  rw [hcount] at this
  exact this

@[category test, AMS 11]
theorem a_1 : a 1 = 5 :=
  term_of_count (by norm_num) (by decide) (by decide)

@[category test, AMS 11]
theorem a_2 : a 2 = 41 :=
  term_of_count (by norm_num) (by decide) (by decide)

@[category test, AMS 11]
theorem a_3 : a 3 = 137 :=
  term_of_count (by norm_num) (by decide) (by decide)

@[category test, AMS 11]
theorem a_4 : a 4 = 281 :=
  term_of_count (by norm_num) (by decide) (by decide)

@[category test, AMS 11]
theorem a_5 : a 5 = 617 :=
  term_of_count (by norm_num) (by decide) (by decide)

/--
"It is not known whether there are infinitely many primes of such form."
- [OEIS A262340](https://oeis.org/A262340)
-/
@[category research open, question, AMS 11]
theorem conjecture :
    Set.Infinite {n : ℕ | A n} := by
  sorry

end OeisA262340
