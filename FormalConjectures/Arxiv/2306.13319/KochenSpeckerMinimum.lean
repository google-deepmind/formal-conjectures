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
# Minimum size of a real Kochen–Specker system in dimension three

Choose finitely many distinct lines through the origin in $\mathbb R^3$. A 010-coloring
assigns a bit to each line so that every orthogonal pair has at most one $1$ and every
orthogonal triple has exactly one $1$. The minimum Kochen–Specker problem asks for the
fewest lines that have no such coloring.

The original definition applies the pair rule even when the pair lies in no orthogonal
triple of the system. There is no requirement to complete pairs to triples.

*References:*
- Z. Li, C. Bright and V. Ganesh, *A SAT Solver + Computer Algebra Attack on the Minimum
  Kochen–Specker Problem*, [arXiv:2306.13319](https://arxiv.org/abs/2306.13319), Section 1.1
  and Definitions 1–3.
- Z. Li and V. Ganesh, *Climbing the SkyLadder: A Certified Lower Bound of 25 for
  Kochen–Specker Sets in $\mathbb R^3$*, [arXiv:2611.35799](https://arxiv.org/abs/2611.35799),
  Section 2 and Theorem 2.
-/

@[expose] public section

namespace Arxiv.«2306.13319»

variable {n : ℕ}

/-- Unit representatives of distinct lines. On the unit sphere, collinear vectors are
equal or antipodal. -/
def IsVectorSystem (v : Fin n → Fin 3 → ℝ) : Prop :=
  (∀ i, v i ⬝ᵥ v i = 1) ∧
    ∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ -v j

/-- The pair rule excludes two ones. The triple rule excludes three zeros. -/
def Is010Coloring (v : Fin n → Fin 3 → ℝ) (c : Fin n → Bool) : Prop :=
  (∀ i j, v i ⬝ᵥ v j = 0 → ¬ (c i = true ∧ c j = true)) ∧
    ∀ i j k, v i ⬝ᵥ v j = 0 → v j ⬝ᵥ v k = 0 → v k ⬝ᵥ v i = 0 →
      c i = true ∨ c j = true ∨ c k = true

/-- A Kochen–Specker vector system is a vector system with no 010-coloring. -/
def IsKS (v : Fin n → Fin 3 → ℝ) : Prop :=
  IsVectorSystem v ∧ ¬ ∃ c, Is010Coloring v c

@[category test, AMS 5 81]
theorem empty_not_ks (v : Fin 0 → Fin 3 → ℝ) : ¬ IsKS v := by
  intro h
  exact h.2 ⟨fun _ => false, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩

@[category API, AMS 5 81]
theorem IsVectorSystem.ne_zero {v : Fin n → Fin 3 → ℝ} (h : IsVectorSystem v) (i : Fin n) :
    v i ≠ 0 := by
  intro hi
  have hunit := h.1 i
  simp [hi] at hunit

@[category test, AMS 5 81]
theorem duplicate_not_vectorSystem (x : Fin 3 → ℝ) : ¬ IsVectorSystem ![x, x] := by
  intro h
  exact (h.2 0 1 (by decide)).1 rfl

@[category test, AMS 5 81]
theorem antipodes_not_vectorSystem (x : Fin 3 → ℝ) : ¬ IsVectorSystem ![x, -x] := by
  intro h
  exact (h.2 1 0 (by decide)).2 rfl

/-- The three standard coordinate directions. -/
def axis (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

@[category test, AMS 5 81]
theorem axis_dot (i j : Fin 3) : axis i ⬝ᵥ axis j = if i = j then 1 else 0 := by
  unfold axis
  rw [single_one_dotProduct]
  by_cases h : i = j
  · subst j
    simp
  · rw [Pi.single_eq_of_ne h, ite_eq_right h]

@[category test, AMS 5 81]
theorem axis_orthogonal (i j : Fin 3) : axis i ⬝ᵥ axis j = 0 ↔ i ≠ j := by
  rw [axis_dot]
  by_cases h : i = j <;> simp [h]

@[category test, AMS 5 81]
theorem axes_vectorSystem : IsVectorSystem axis := by
  refine ⟨fun i => by simp [axis_dot], ?_⟩
  intro i j hij
  have h := (axis_orthogonal i j).2 hij
  constructor
  · intro heq
    rw [heq, axis_dot] at h
    simp at h
  · intro heq
    rw [heq, neg_dotProduct, axis_dot] at h
    simp at h

@[category test, AMS 5 81]
theorem axes_coloring : Is010Coloring axis ![true, false, false] := by
  simp only [Is010Coloring, axis_orthogonal]
  decide

@[category test, AMS 5 81]
theorem axes_not_all_zero : ¬ Is010Coloring axis (fun _ => false) := by
  simp only [Is010Coloring, axis_orthogonal]
  decide

/-- The pair rule also applies to a two-vector system. -/
@[category test, AMS 5 81]
theorem two_axes_not_both_one : ¬ Is010Coloring ![axis 0, axis 1] (fun _ => true) := by
  intro h
  exact h.1 0 1 ((axis_orthogonal 0 1).2 (by decide)) ⟨rfl, rfl⟩

/-- The minimum number of lines in a three-dimensional real Kochen–Specker system. -/
def kochen_specker_minimum.answer : ℕ := sorry

/-- What is the minimum size of an original Kochen–Specker vector system in $\mathbb R^3$? -/
@[category research open, question value, AMS 5 81]
theorem kochen_specker_minimum :
    IsLeast {n : ℕ | ∃ v : Fin n → Fin 3 → ℝ, IsKS v} kochen_specker_minimum.answer := by
  sorry

end Arxiv.«2306.13319»
