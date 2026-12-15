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
# The large sets conjecture

A set $D$ of positive integers is *$r$-large* if every $r$-colouring of the positive integers
contains arbitrarily long monochromatic arithmetic progressions whose common difference lies in
$D$, and *large* if it is $r$-large for every $r$. By van der Waerden's theorem the set of all
positive integers is large. Brown, Graham and Landman [BGL99] conjectured that every $2$-large
set is large. Alweiss and Farhangi [AF26] disproved the conjecture by constructing a set that is
$2$-large but not $3$-large.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/the_large_sets_conjecture)
* [Wikipedia](https://en.wikipedia.org/wiki/Large_set_%28Ramsey_theory%29)
* [BGL99] Brown, T. C., Graham, R. L. and Landman, B. M. (1999). "On the set of common
  differences in van der Waerden's theorem on arithmetic progressions."
  *Canad. Math. Bull.* 42, pp. 25--36.
* [AF26] Alweiss, R. and Farhangi, S. (2026). "$2$-large sets and nil-Bohr recurrence: a
  disproof of the $2$-large is large conjecture." arXiv preprint
  [arXiv:2610.16605](https://arxiv.org/abs/2610.16605).
-/

@[expose] public section

namespace LargeSetsConjecture

/-- `D` is **`r`-large** if for every colouring of `ℕ` with `r` colours and every length `k` there
is a monochromatic arithmetic progression `a, a + d, …, a + (k - 1) d` of positive integers whose
common difference `d` is a positive element of `D`. -/
def IsRLarge (r : ℕ) (D : Set ℕ) : Prop :=
  ∀ c : ℕ → Fin r, ∀ k : ℕ, ∃ a d, 0 < a ∧ 0 < d ∧ d ∈ D ∧ ∀ i < k, c (a + i * d) = c a

/-- `D` is **large** if it is `r`-large for every `r`. -/
def IsLarge (D : Set ℕ) : Prop :=
  ∀ r, IsRLarge r D

/--
**The large sets conjecture** [BGL99], disproved in [AF26] (an arXiv preprint).

The conjecture states that every $2$-large set of positive integers is large.
-/
@[category research solved, AMS 5 11]
theorem large_sets_conjecture : ¬ ∀ D : Set ℕ, IsRLarge 2 D → IsLarge D := by
  sorry

/--
The disproof of [AF26] (an arXiv preprint): some set of positive integers is $2$-large but not
$3$-large.
-/
@[category research solved, AMS 5 11]
theorem large_sets_conjecture.variants.two_large_not_three_large :
    ∃ D : Set ℕ, IsRLarge 2 D ∧ ¬ IsRLarge 3 D := by
  sorry

/-- **Van der Waerden's theorem**: the set of all positive integers is large. -/
@[category textbook, AMS 5 11]
theorem isLarge_univ : IsLarge Set.univ := by
  intro r c k
  obtain ⟨d, hd, b, col, h⟩ :=
    Combinatorics.exists_mono_homothetic_copy (Finset.range k) fun n => c (n + 1)
  refine ⟨b + 1, d, Nat.succ_pos _, hd, trivial, fun i hi => ?_⟩
  have h0 := h 0 (Finset.mem_range.mpr (by omega))
  have h1 := h i (Finset.mem_range.mpr hi)
  simp only [smul_eq_mul, mul_zero, zero_add] at h0 h1
  rw [h0, show b + 1 + i * d = d * i + b + 1 by ring, h1]

/-- The set of odd numbers is not $2$-large: colour each integer by its parity. -/
@[category test, AMS 5 11]
theorem not_isRLarge_two_odd : ¬ IsRLarge 2 {d | Odd d} := by
  intro h
  obtain ⟨a, d, -, -, hd, hmono⟩ := h (fun n => ⟨n % 2, Nat.mod_lt _ (by norm_num)⟩) 2
  have h1 := hmono 1 (by norm_num)
  simp only [one_mul, Fin.mk.injEq] at h1
  obtain ⟨m, rfl⟩ := hd
  omega

end LargeSetsConjecture
