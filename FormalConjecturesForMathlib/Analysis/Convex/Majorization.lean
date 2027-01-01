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

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Majorization of finite real vectors

By the Hardy–Littlewood–Pólya theorem, a finite real vector `p` is majorized by `q`
(written `p ≺ q`) if and only if `p = D *ᵥ q` for some doubly stochastic matrix `D`.
This file defines `Majorization.Majorized` via Mathlib's `doublyStochastic` and proves
its basic properties (reflexivity, transitivity, permutation invariance, and Schur-convexity
of separable convex sums).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Majorization

/-- Majorization of finite real vectors via the Hardy–Littlewood–Pólya characterization:
`p ≺ q` iff `p = D *ᵥ q` for some doubly stochastic matrix `D`. -/
def Majorized {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) : Prop :=
  ∃ D ∈ doublyStochastic ℝ ι, D *ᵥ q = p

/-- Majorization is reflexive. -/
theorem Majorized.refl {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    Majorized p p :=
  ⟨1, one_mem _, Matrix.one_mulVec p⟩

/-- Majorization is transitive. -/
theorem Majorized.trans {ι : Type*} [Fintype ι] [DecidableEq ι] {p q s : ι → ℝ}
    (hpq : Majorized p q) (hqs : Majorized q s) : Majorized p s := by
  rcases hpq with ⟨D₁, hD₁, h₁⟩
  rcases hqs with ⟨D₂, hD₂, h₂⟩
  exact ⟨D₁ * D₂, mul_mem hD₁ hD₂, by rw [← Matrix.mulVec_mulVec, h₂, h₁]⟩

/-- Any permutation of coordinates is majorized by the original vector. -/
theorem Majorized.of_perm {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ι → ℝ}
    {σ : Equiv.Perm ι} (h : p = q ∘ σ) : Majorized p q := by
  subst h
  exact ⟨σ.permMatrix ℝ, permMatrix_mem_doublyStochastic, Matrix.permMatrix_mulVec σ⟩

/-- Majorization cannot increase the sum of a convex function of the entries. -/
theorem Majorized.sum_convex_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ι → ℝ} (h : Majorized p q) {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    (∑ i, f (p i)) ≤ ∑ i, f (q i) := by
  obtain ⟨D, hD, rfl⟩ := h
  calc
    _ ≤ ∑ i, ∑ j, D i j * f (q j) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [Matrix.mulVec, dotProduct, smul_eq_mul] using
        (hf.map_sum_le (t := Finset.univ) (w := D i) (p := q)
          (fun j _ => nonneg_of_mem_doublyStochastic hD)
          (sum_row_of_mem_doublyStochastic hD i) (fun _ _ => Set.mem_univ _))
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hD, one_mul]

end Majorization
