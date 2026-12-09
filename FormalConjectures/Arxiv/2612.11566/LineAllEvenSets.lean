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
# Line-all-even sets

A finite nonempty set $S \subset \mathbb{R}^d$ is *all-even* if, in every direction, an even
number of parallel hyperplanes meet $S$. It is *line-all-even* if, in every direction, an even
number of parallel lines meet $S$. In the plane the two notions agree, and in $\mathbb{R}^3$ every
all-even set is line-all-even.

Seoane-Sepúlveda asked whether every nonempty finite set in $\mathbb{R}^3$ has a
one-dimensional projection of odd cardinality, that is, whether no all-even set exists in
$\mathbb{R}^3$. Kalmanovich and Nivasch construct line-all-even sets that span $\mathbb{R}^d$ for
every $d \ge 3$, of size $8 \cdot 5^{d-2}$, and leave the all-even question open. They also ask for
the smallest non-planar line-all-even set in $\mathbb{R}^3$: the smallest known has $40$ points,
and a spanning one needs at least $10$.

*Reference:* [arxiv/2612.11566](https://arxiv.org/abs/2612.11566)
**Line-all-even sets in all dimensions**
by *Daniel Kalmanovich and Gabriel Nivasch*
-/

@[expose] public section

namespace Arxiv.«2612.11566»

/-- The number of hyperplanes perpendicular to `u` that meet `S`. -/
noncomputable def hyperplaneCount {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : ℕ :=
  ((fun p => inner ℝ p u) '' S).ncard

/-- The number of lines parallel to `u` that meet `S`. -/
noncomputable def lineCount {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : ℕ :=
  ((Submodule.span ℝ {u}).mkQ '' S).ncard

/-- A finite nonempty set is *all-even* if every direction has an even number of occupied
parallel hyperplanes. -/
def IsAllEven {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  S.Finite ∧ S.Nonempty ∧ ∀ u, u ≠ 0 → Even (hyperplaneCount S u)

/-- A finite nonempty set is *line-all-even* if every direction has an even number of occupied
parallel lines. -/
def IsLineAllEven {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  S.Finite ∧ S.Nonempty ∧ ∀ u, u ≠ 0 → Even (lineCount S u)

/--
Does every nonempty finite set in $\mathbb{R}^3$ have a one-dimensional projection of odd
cardinality? Equivalently, is there no all-even set in $\mathbb{R}^3$? (Seoane-Sepúlveda.)
-/
@[category research open, question, AMS 52]
theorem no_all_even_set_in_R3 :
    ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S.Finite → S.Nonempty →
      ∃ u, u ≠ 0 ∧ Odd (hyperplaneCount S u) := by
  sorry

/--
**Theorem 1.1.** For every $d \ge 3$ there is a line-all-even set that affinely spans
$\mathbb{R}^d$ and has $8 \cdot 5^{d-2}$ points.
-/
@[category research solved, AMS 52]
theorem no_all_even_set_in_R3.variants.line_all_even_spanning (d : ℕ) (hd : 3 ≤ d) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      IsLineAllEven S ∧ affineSpan ℝ S = ⊤ ∧ S.ncard = 8 * 5 ^ (d - 2) := by
  sorry

def smallest_non_planar_line_all_even.answer : ℕ := sorry

/--
What is the smallest cardinality of a non-planar line-all-even set in $\mathbb{R}^3$
(Problem 5.1)? A set of $40$ points is known, and at least $10$ are needed.
-/
@[category research open, question value, AMS 52]
theorem smallest_non_planar_line_all_even :
    IsLeast {n : ℕ | ∃ S : Set (EuclideanSpace ℝ (Fin 3)),
      IsLineAllEven S ∧ affineSpan ℝ S = ⊤ ∧ S.ncard = n}
      smallest_non_planar_line_all_even.answer := by
  sorry

end Arxiv.«2612.11566»
