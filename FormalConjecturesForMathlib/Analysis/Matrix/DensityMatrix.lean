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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic

/-!
# Density matrices

A finite-dimensional quantum state is represented by a *density matrix*: a positive
semidefinite complex square matrix of trace `1`. This file defines `Matrix.IsDensityMatrix`
and proves basic lemmas about it.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A density matrix is positive semidefinite. -/
theorem IsDensityMatrix.posSemidef {ι : Type*} [Fintype ι] {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsDensityMatrix) : ρ.PosSemidef :=
  hρ.1

/-- A density matrix has trace `1`. -/
theorem IsDensityMatrix.trace_eq_one {ι : Type*} [Fintype ι] {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsDensityMatrix) : ρ.trace = 1 :=
  hρ.2

/-- A density matrix is Hermitian. -/
theorem IsDensityMatrix.isHermitian {ι : Type*} [Fintype ι] {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsDensityMatrix) : ρ.IsHermitian :=
  hρ.1.isHermitian

/-- The projector onto a coordinate basis vector is a density matrix. -/
theorem isDensityMatrix_single_diag_one {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι) :
    IsDensityMatrix (Matrix.single u u (1 : ℂ)) := by
  refine ⟨?_, Matrix.trace_single_eq_same _ _⟩
  rw [← Matrix.diagonal_single]
  exact Matrix.posSemidef_diagonal_iff.mpr fun j => by
    by_cases h : u = j <;> simp [h, eq_comm]

end Matrix
