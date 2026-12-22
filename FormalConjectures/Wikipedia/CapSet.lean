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
distinct elements $x, y, z$ with $x + y + z = 0$, that is, no three points on a line. The *cap set
problem* asks for the size $c(n)$ of the largest cap set in $(\mathbb{Z}/3\mathbb{Z})^n$. The
first values are $c(0), c(1), \ldots = 1, 2, 4, 9, 20, 45, 112, \ldots$, and $c(n)$ is unknown in
general.

The set $\{0, 1\}^n$ is a cap set of size $2^n$. Ellenberg and Gijswijt (2017), following the
solution of the analogous problem in $(\mathbb{Z}/4\mathbb{Z})^n$ by Croot, Lev and Pach, proved
$c(n) \le 2.756^n$, and the best known lower bound is of the form $c(n) \ge 2.2202^n$.

*References:*
- [Wikipedia: Cap set](https://en.wikipedia.org/wiki/Cap_set)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- [OEIS A090245](https://oeis.org/A090245)
- J. Ellenberg, D. Gijswijt, *On large subsets of $\mathbb{F}_q^n$ with no three-term arithmetic
  progression*, Ann. of Math. 185 (2017), 339–343.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace CapSet

/-- The affine space $(\mathbb{Z}/3\mathbb{Z})^n$. -/
abbrev Point (n : ℕ) := Fin n → ZMod 3

/-- A *cap set* is a set of points containing no three distinct points that sum to zero. -/
def IsCap {n : ℕ} (A : Finset (Point n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0

instance {n : ℕ} (A : Finset (Point n)) : Decidable (IsCap A) := by
  unfold IsCap; infer_instance

/-- A line contains three distinct points, so a cap set meets every line in at most two
points. -/
@[category API, AMS 5 51]
theorem IsCap.not_isCap_triple {n : ℕ} {x y z : Point n} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (h : x + y + z = 0) : ¬ IsCap {x, y, z} := by
  intro hc
  exact hc x (by simp) y (by simp) z (by simp) hxy hxz hyz h

/-- The largest size $c(n)$ of a cap set in $(\mathbb{Z}/3\mathbb{Z})^n$. -/
noncomputable def capSetNumber (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset (Point n), IsCap A ∧ A.card = k}

/-- The answer to the cap set problem. -/
def cap_set_problem.answer : ℕ → ℕ := sorry

/--
**The cap set problem.** What is the largest size $c(n)$ of a subset of
$(\mathbb{Z}/3\mathbb{Z})^n$ containing no three distinct points on a line?
-/
@[category research open, question value, AMS 5 51]
theorem cap_set_problem (n : ℕ) : capSetNumber n = cap_set_problem.answer n := by
  sorry

@[category API, AMS 5 51]
theorem capSetNumber_le {n k : ℕ} (h : ∀ A : Finset (Point n), IsCap A → A.card ≤ k) :
    capSetNumber n ≤ k := by
  apply csSup_le
  · exact ⟨0, ∅, fun x hx => by simp at hx, rfl⟩
  · rintro m ⟨A, hA, rfl⟩
    exact h A hA

@[category API, AMS 5 51]
theorem le_capSetNumber {n : ℕ} {A : Finset (Point n)} (hA : IsCap A) :
    A.card ≤ capSetNumber n := by
  apply le_csSup
  · refine ⟨Fintype.card (Point n), ?_⟩
    rintro m ⟨B, -, rfl⟩
    exact Finset.card_le_univ B
  · exact ⟨A, hA, rfl⟩

/-! ### Small cases -/

/-- The point of $(\mathbb{Z}/3\mathbb{Z})^1$ with coordinate $a$. -/
def p1 (a : ZMod 3) : Point 1 := fun _ => a

/-- The point $(a, b)$ of $(\mathbb{Z}/3\mathbb{Z})^2$. -/
def p2 (a b : ZMod 3) : Point 2 := ![a, b]

/-- Any two points of $(\mathbb{Z}/3\mathbb{Z})^1$ form a cap set. -/
@[category test, AMS 5 51]
theorem isCap_pair_one : IsCap ({p1 0, p1 1} : Finset (Point 1)) := by decide

/-- The three points of $(\mathbb{Z}/3\mathbb{Z})^1$ sum to zero, so they do not form a cap
set. -/
@[category test, AMS 5 51]
theorem not_isCap_univ_one : ¬ IsCap (Finset.univ : Finset (Point 1)) := by decide

/-- $c(1) = 2$. -/
@[category test, AMS 5 51]
theorem capSetNumber_one : capSetNumber 1 = 2 := by
  refine le_antisymm (capSetNumber_le fun A hA => ?_) ?_
  · by_contra hlt
    push Not at hlt
    have hcard : 3 ≤ A.card := hlt
    have huniv : A = Finset.univ :=
      Finset.eq_univ_of_card A (le_antisymm (Finset.card_le_univ A) (by
        have hu : Fintype.card (Point 1) = 3 := by decide
        omega))
    exact not_isCap_univ_one (huniv ▸ hA)
  · have := le_capSetNumber isCap_pair_one
    have h2 : ({p1 0, p1 1} : Finset (Point 1)).card = 2 := by decide
    omega

/-- The four points $(0,0), (0,1), (1,0), (1,1)$ form a cap set. -/
@[category test, AMS 5 51]
theorem isCap_square : IsCap ({p2 0 0, p2 0 1, p2 1 0, p2 1 1} : Finset (Point 2)) := by decide

/-- A cap set in $(\mathbb{Z}/3\mathbb{Z})^2$ has at most $4$ points. -/
@[category API, AMS 5 51]
theorem card_le_four_of_isCap_two {A : Finset (Point 2)} (hA : IsCap A) : A.card ≤ 4 := by
  by_contra hlt
  push Not at hlt
  -- Some three points of `A` sum to zero: checked by enumerating the subsets of the plane.
  have : ∀ B : Finset (Point 2), 5 ≤ B.card → ¬ IsCap B := by decide
  exact this A hlt hA

/-- $c(2) = 4$. -/
@[category test, AMS 5 51]
theorem capSetNumber_two : capSetNumber 2 = 4 := by
  refine le_antisymm (capSetNumber_le fun A hA => card_le_four_of_isCap_two hA) ?_
  have := le_capSetNumber isCap_square
  have h4 : ({p2 0 0, p2 0 1, p2 1 0, p2 1 1} : Finset (Point 2)).card = 4 := by decide
  omega

end CapSet
