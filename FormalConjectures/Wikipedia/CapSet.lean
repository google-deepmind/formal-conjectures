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
# The cap set problem

A *cap set* is a subset of the affine space $(\mathbb{Z}/3\mathbb{Z})^n$ containing no three
distinct elements $x, y, z$ with $x + y + z = 0$, that is, no three points on a line (equivalently,
no nontrivial three-term arithmetic progression, since $x + z = y + y$ in characteristic $3$ is
equivalent to $x + y + z = 0$). The *cap set problem* asks for the size $c(n)$ of the largest cap
set in $(\mathbb{Z}/3\mathbb{Z})^n$. The first values are
$c(0), c(1), \ldots = 1, 2, 4, 9, 20, 45, 112, \ldots$, and $c(n)$ is unknown in general.

The set $\{0, 1\}^n$ is a cap set of size $2^n$. Ellenberg and Gijswijt (2017), following the
solution of the analogous problem in $(\mathbb{Z}/4\mathbb{Z})^n$ by Croot, Lev and Pach, proved
$c(n) \le 2.756^n$, while asymptotic lower bounds of the form $c(n) \ge (\alpha - o(1))^n$ have
been progressively improved (see Hametner and Tyrrell (2026), §1.1 and Corollary 1.2).

*References:*
- [Wikipedia: Cap set](https://en.wikipedia.org/wiki/Cap_set)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- [OEIS A090245](https://oeis.org/A090245)
- J. Ellenberg, D. Gijswijt, *On large subsets of $\mathbb{F}_q^n$ with no three-term arithmetic
  progression*, Ann. of Math. 185 (2017), 339–343.
- C. Hametner and F. Tyrrell, *New lower bounds for cap sets* (2026), §1.1 and Corollary 1.2,
  [arXiv:2606.12194](https://arxiv.org/abs/2606.12194v2).
-/

@[expose] public section

namespace CapSet

/-- The affine space $(\mathbb{Z}/3\mathbb{Z})^n$. -/
abbrev Point (n : ℕ) := Fin n → ZMod 3

/-- A *cap set* in $(\mathbb{Z}/3\mathbb{Z})^n$ is a set with no nontrivial three-term arithmetic
progression. In characteristic $3$, $x + z = y + y$ is equivalent to $x + y + z = 0$, and if two
entries of such a triple coincide then all three coincide. -/
abbrev IsCap {n : ℕ} (A : Set (Point n)) : Prop := ThreeAPFree A

/-- The largest size $c(n)$ of a cap set in $(\mathbb{Z}/3\mathbb{Z})^n$. -/
noncomputable abbrev capSetNumber (n : ℕ) : ℕ :=
  addRothNumber (Finset.univ : Finset (Point n))

/-- The answer to the cap set problem. -/
def cap_set_problem.answer : ℕ → ℕ := sorry

/--
**The cap set problem.** What is the largest size $c(n)$ of a subset of
$(\mathbb{Z}/3\mathbb{Z})^n$ containing no three distinct points on a line?
-/
@[category research open, question value, AMS 5 51]
theorem cap_set_problem (n : ℕ) : capSetNumber n = cap_set_problem.answer n := by
  sorry

/-! ### Small cases -/

/-- The point of $(\mathbb{Z}/3\mathbb{Z})^1$ with coordinate $a$. -/
def p1 (a : ZMod 3) : Point 1 := fun _ => a

/-- Any two points of $(\mathbb{Z}/3\mathbb{Z})^1$ form a cap set. -/
@[category test, AMS 5 51]
theorem isCap_pair_one : IsCap ({p1 0, p1 1} : Set (Point 1)) := by
  intro x hx y hy z hz h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  all_goals first | rfl | (exfalso; have := congrFun h 0; revert this; decide)

/-- The three points of $(\mathbb{Z}/3\mathbb{Z})^1$ do not form a cap set. -/
@[category test, AMS 5 51]
theorem not_isCap_univ_one : ¬ IsCap (Set.univ : Set (Point 1)) := by
  intro h
  have h01 := h (Set.mem_univ (p1 0)) (Set.mem_univ (p1 1)) (Set.mem_univ (p1 2)) (by
    ext i; fin_cases i; decide)
  have := congrFun h01 0
  revert this; decide

/-- $c(1) = 2$. -/
@[category test, AMS 5 51]
theorem capSetNumber_one : capSetNumber 1 = 2 := by
  apply le_antisymm
  · obtain ⟨A, -, hcard, hA⟩ := addRothNumber_spec (Finset.univ : Finset (Point 1))
    change addRothNumber (Finset.univ : Finset (Point 1)) ≤ 2
    rw [← hcard]
    by_contra hlt
    push Not at hlt
    have huniv : A = Finset.univ := Finset.eq_univ_of_card A (le_antisymm (Finset.card_le_univ A)
      (by have : Fintype.card (Point 1) = 3 := by decide
          omega))
    rw [huniv, Finset.coe_univ] at hA
    exact not_isCap_univ_one hA
  · have hle : ({p1 0, p1 1} : Finset (Point 1)).card ≤ capSetNumber 1 :=
      ThreeAPFree.le_addRothNumber (by simpa using isCap_pair_one) (Finset.subset_univ _)
    have h2 : ({p1 0, p1 1} : Finset (Point 1)).card = 2 := by decide
    omega

end CapSet
