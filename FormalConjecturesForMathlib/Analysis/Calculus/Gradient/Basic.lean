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

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

/-!
# Gradients of linear functionals

The gradient of $y \mapsto \langle e, y \rangle$ is the constant $e$, and the gradient of
$y \mapsto -\langle e, y \rangle$ is $-e$.
-/

open InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The function $y \mapsto \langle e, y \rangle$ has gradient $e$ at every point. -/
theorem hasGradientAt_inner_const_left (e x : F) :
    HasGradientAt (fun y => ⟪e, y⟫_ℝ) e x := by
  have h : HasFDerivAt (fun y => ⟪e, y⟫_ℝ) (toDual ℝ F e) x := (toDual ℝ F e).hasFDerivAt
  rwa [hasFDerivAt_iff_hasGradientAt, LinearIsometryEquiv.symm_apply_apply] at h

/-- The gradient of $y \mapsto \langle e, y \rangle$ is $e$. -/
theorem gradient_inner_const_left (e x : F) : gradient (fun y => ⟪e, y⟫_ℝ) x = e :=
  (hasGradientAt_inner_const_left e x).gradient

/-- The gradient of $y \mapsto -\langle e, y \rangle$ is $-e$. -/
theorem gradient_neg_inner_const_left (e x : F) : gradient (fun y => -⟪e, y⟫_ℝ) x = -e := by
  have h : HasFDerivAt (fun y => -⟪e, y⟫_ℝ) (-toDual ℝ F e) x := (toDual ℝ F e).hasFDerivAt.neg
  rw [hasFDerivAt_iff_hasGradientAt, map_neg, LinearIsometryEquiv.symm_apply_apply] at h
  exact h.gradient
