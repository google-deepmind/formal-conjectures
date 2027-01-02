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
# Primes sandwiched between practical numbers

OEIS A210479 lists the primes $p$ such that both $p - 1$ and $p + 1$ are practical numbers,
beginning with $3, 5, 7, 17, 19, 29, 31, 41, \dots$. A positive integer is *practical* if every
positive integer up to it is a sum of distinct divisors of it. Zhi-Wei Sun called the triple
$(p - 1, p, p + 1)$ a *sandwich of the first kind* and conjectured that there are infinitely many
such sandwiches.

*References:*
- [A210479](https://oeis.org/A210479)
- [A005153](https://oeis.org/A005153)
- Z.-W. Sun, "Conjectures on representations involving primes",
  [arXiv:1211.1588](https://arxiv.org/abs/1211.1588).
-/

@[expose] public section

namespace OeisA210479

/-- $2$ is a practical number. -/
@[category test, AMS 11]
theorem isPractical_two : Nat.IsPractical 2 := by
  intro m hm
  have hd : Nat.divisors 2 = {1, 2} := by decide
  interval_cases m
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{2}, by rw [hd, Finset.coe_subset]; decide, by simp⟩

/-- $4$ is a practical number. -/
@[category test, AMS 11]
theorem isPractical_four : Nat.IsPractical 4 := by
  intro m hm
  have hd : Nat.divisors 4 = {1, 2, 4} := by decide
  interval_cases m
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{2}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{1, 2}, by rw [hd, Finset.coe_subset]; decide, by decide⟩
  · exact ⟨{4}, by rw [hd, Finset.coe_subset]; decide, by simp⟩

/-- $6$ is a practical number. -/
@[category test, AMS 11]
theorem isPractical_six : Nat.IsPractical 6 := by
  intro m hm
  have hd : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  interval_cases m
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{2}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{3}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{1, 3}, by rw [hd, Finset.coe_subset]; decide, by decide⟩
  · exact ⟨{2, 3}, by rw [hd, Finset.coe_subset]; decide, by decide⟩
  · exact ⟨{6}, by rw [hd, Finset.coe_subset]; decide, by simp⟩

/-- $8$ is a practical number. -/
@[category test, AMS 11]
theorem isPractical_eight : Nat.IsPractical 8 := by
  intro m hm
  have hd : Nat.divisors 8 = {1, 2, 4, 8} := by decide
  interval_cases m
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{2}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{1, 2}, by rw [hd, Finset.coe_subset]; decide, by decide⟩
  · exact ⟨{4}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{1, 4}, by rw [hd, Finset.coe_subset]; decide, by decide⟩
  · exact ⟨{2, 4}, by rw [hd, Finset.coe_subset]; decide, by decide⟩
  · exact ⟨{1, 2, 4}, by rw [hd, Finset.coe_subset]; decide, by decide⟩
  · exact ⟨{8}, by rw [hd, Finset.coe_subset]; decide, by simp⟩

/-- $3$ is a prime sandwiched between the practical numbers $2$ and $4$. -/
@[category test, AMS 11]
theorem sandwich_three : Nat.Prime 3 ∧ Nat.IsPractical (3 - 1) ∧ Nat.IsPractical (3 + 1) :=
  ⟨by norm_num, isPractical_two, isPractical_four⟩

/-- $5$ is a prime sandwiched between the practical numbers $4$ and $6$. -/
@[category test, AMS 11]
theorem sandwich_five : Nat.Prime 5 ∧ Nat.IsPractical (5 - 1) ∧ Nat.IsPractical (5 + 1) :=
  ⟨by norm_num, isPractical_four, isPractical_six⟩

/-- $7$ is a prime sandwiched between the practical numbers $6$ and $8$. -/
@[category test, AMS 11]
theorem sandwich_seven : Nat.Prime 7 ∧ Nat.IsPractical (7 - 1) ∧ Nat.IsPractical (7 + 1) :=
  ⟨by norm_num, isPractical_six, isPractical_eight⟩

/--
Sun's conjecture: there are infinitely many primes $p$ such that $p - 1$ and $p + 1$ are both
practical numbers.
-/
@[category research open, AMS 11]
theorem conjecture :
    Set.Infinite {p : ℕ | p.Prime ∧ Nat.IsPractical (p - 1) ∧ Nat.IsPractical (p + 1)} := by
  sorry

end OeisA210479
