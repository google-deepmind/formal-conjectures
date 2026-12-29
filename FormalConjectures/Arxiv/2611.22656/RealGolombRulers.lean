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
# Golomb rulers with real marks

An integer Golomb ruler measures a different distance with each pair of marks.
Notik allows real marks, requiring all distances to be at least one and any two of them
to differ by at least one. Can this relaxation ever shorten the best ruler?

*References:*
* E. Notik, [Golomb rulers with real marks](https://arxiv.org/abs/2611.22656v3),
  Definition 1 and Section 10, first question.
* [OEIS A003022](https://oeis.org/A003022), optimal integer lengths.
-/

@[expose] public section

namespace Arxiv.«2611.22656»

/-- A normalized ruler with $k+1$ marks and unit separation as in Definition 1.
For integer marks, unit separation of the distances is equivalent to their distinctness. -/
def IsRuler {R : Type*} [Ring R] [LinearOrder R] {k : ℕ} (x : Fin (k + 1) → R) : Prop :=
  x 0 = 0 ∧
  (∀ i j, i < j → 1 ≤ x j - x i) ∧
  ∀ i j u v, i < j → u < v → (i, j) ≠ (u, v) →
    1 ≤ |(x j - x i) - (x v - x u)|

/-- The unit lower bound on each forward difference forces the marks to increase. -/
@[category API, AMS 5 11]
theorem IsRuler.strictMono {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {k : ℕ} {x : Fin (k + 1) → R} (h : IsRuler x) : StrictMono x :=
  fun i j hij => sub_pos.mp (lt_of_lt_of_le zero_lt_one (h.2.1 i j hij))

/-- Every integer ruler is feasible over the reals. -/
@[category API, AMS 5 11]
theorem IsRuler.cast_real {k : ℕ} {x : Fin (k + 1) → ℤ} (h : IsRuler x) :
    IsRuler (fun i => (x i : ℝ)) := by
  refine ⟨by simp [h.1], ?_, ?_⟩
  · intro i j hij
    change (1 : ℝ) ≤ (x j : ℝ) - x i
    exact_mod_cast h.2.1 i j hij
  · intro i j u v hij huv hne
    change (1 : ℝ) ≤ |((x j : ℝ) - x i) - ((x v : ℝ) - x u)|
    exact_mod_cast h.2.2 i j u v hij huv hne

/-- Two marks give only one distance, so its lower bound is essential. -/
@[category API, AMS 5 11]
theorem two_marks_iff (t : ℝ) : IsRuler (![0, t] : Fin 2 → ℝ) ↔ 1 ≤ t := by
  simp +decide [IsRuler, Fin.forall_fin_two]

@[category test, AMS 5 11]
theorem singleton : IsRuler (![0] : Fin 1 → ℤ) := by
  unfold IsRuler
  decide

@[category test, AMS 5 11]
theorem unnormalized : ¬ IsRuler (![1, 2] : Fin 2 → ℤ) := by
  unfold IsRuler
  decide

@[category test, AMS 5 11]
theorem fractional_length : IsRuler (![0, 3 / 2] : Fin 2 → ℝ) := by
  rw [two_marks_iff]
  norm_num

@[category test, AMS 5 11]
theorem too_short : ¬ IsRuler (![0, 1 / 2] : Fin 2 → ℝ) := by
  rw [two_marks_iff]
  norm_num

/-- The four-mark ruler from Lemma 2 measures each distance from $1$ through $6$. -/
@[category test, AMS 5 11]
theorem four_marks : IsRuler (![0, 1, 4, 6] : Fin 4 → ℤ) := by
  unfold IsRuler
  decide

@[category test, AMS 5 11]
theorem repeated_distance : ¬ IsRuler (![0, 1, 2] : Fin 3 → ℤ) := by
  unfold IsRuler
  decide

/-- The distances $1$ and $3/2$ are distinct but less than one unit apart. -/
@[category test, AMS 5 11]
theorem distances_too_close : ¬ IsRuler (![0, 1, 5 / 2] : Fin 3 → ℝ) := by
  intro h
  have hgap := h.2.2 0 1 1 2 (by decide) (by decide) (by decide)
  change (1 : ℝ) ≤ |(1 - 0) - (5 / 2 - 1)| at hgap
  norm_num at hgap

/-- Is $G_{\mathbb R}(n)=G_{\mathbb Z}(n)$ for every $n$? Equivalently, for every real
ruler, is there an integer ruler with the same number of marks and no greater length?
Here $n=k+1$, so the last mark has index $k$. -/
@[category research open, question, AMS 5 11]
theorem real_and_integer_optima_agree :
    ∀ (k : ℕ) (x : Fin (k + 1) → ℝ), IsRuler x →
      ∃ y : Fin (k + 1) → ℤ, IsRuler y ∧ (y (Fin.last k) : ℝ) ≤ x (Fin.last k) := by
  sorry

end Arxiv.«2611.22656»
