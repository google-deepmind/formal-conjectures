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

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.SetAlgebra

@[expose] public section

/-!
# Semialgebraic sets

A set of real vectors with coordinates indexed by `σ` is *semialgebraic* if it is a finite
Boolean combination of sets `{v | f(v) = 0}` and `{v | 0 < f(v)}`, where `f` is a real
polynomial in the coordinates. Any real coefficients are allowed.

The definition uses Mathlib's `generateSetAlgebra`, which closes a family of sets under
complements and finite unions. This file gives the basic memberships.
-/

/-- A set of real vectors with coordinates indexed by `σ` is semialgebraic if it is a finite
Boolean combination of sets `{v | f(v) = 0}` and `{v | 0 < f(v)}`, where `f` is a real polynomial
in the coordinates. Mathlib's `generateSetAlgebra` closes a family of sets under complements and
finite unions. -/
def IsSemialgebraic {σ : Type*} (S : Set (σ → ℝ)) : Prop :=
  S ∈ MeasureTheory.generateSetAlgebra
    (Set.range (fun f : MvPolynomial σ ℝ => {v | MvPolynomial.eval v f = 0}) ∪
      Set.range (fun f : MvPolynomial σ ℝ => {v | 0 < MvPolynomial.eval v f}))

namespace IsSemialgebraic

variable {σ : Type*}

/-- The empty set is semialgebraic. -/
theorem empty : IsSemialgebraic (∅ : Set (σ → ℝ)) :=
  MeasureTheory.isSetAlgebra_generateSetAlgebra.empty_mem

/-- The whole space is semialgebraic. -/
theorem univ : IsSemialgebraic (Set.univ : Set (σ → ℝ)) :=
  MeasureTheory.isSetAlgebra_generateSetAlgebra.univ_mem

/-- The zero set of a real polynomial is semialgebraic. -/
theorem zeroSet (f : MvPolynomial σ ℝ) :
    IsSemialgebraic {v : σ → ℝ | MvPolynomial.eval v f = 0} :=
  MeasureTheory.self_subset_generateSetAlgebra (Or.inl ⟨f, rfl⟩)

/-- The set where a real polynomial is positive is semialgebraic. -/
theorem posSet (f : MvPolynomial σ ℝ) :
    IsSemialgebraic {v : σ → ℝ | 0 < MvPolynomial.eval v f} :=
  MeasureTheory.self_subset_generateSetAlgebra (Or.inr ⟨f, rfl⟩)

/-- The complement of a semialgebraic set is semialgebraic. -/
theorem compl {S : Set (σ → ℝ)} (hS : IsSemialgebraic S) : IsSemialgebraic Sᶜ :=
  MeasureTheory.isSetAlgebra_generateSetAlgebra.compl_mem hS

/-- The union of two semialgebraic sets is semialgebraic. -/
theorem union {S T : Set (σ → ℝ)} (hS : IsSemialgebraic S) (hT : IsSemialgebraic T) :
    IsSemialgebraic (S ∪ T) :=
  MeasureTheory.isSetAlgebra_generateSetAlgebra.union_mem hS hT

end IsSemialgebraic
