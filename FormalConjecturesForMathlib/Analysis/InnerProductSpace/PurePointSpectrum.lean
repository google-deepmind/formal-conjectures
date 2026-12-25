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

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Pure point spectrum for bounded operators on complex Hilbert spaces

A bounded linear operator on a complex inner product space has pure point spectrum when its
eigenvectors with real eigenvalues span a dense subspace.
-/

@[expose] public section

namespace ContinuousLinearMap

/-- A bounded linear operator `T : H →L[ℂ] H` has pure point spectrum when its eigenvectors
with real eigenvalues span a dense subspace of `H`. -/
def HasPurePointSpectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : Prop :=
  (Submodule.span ℂ {ψ : H | ∃ E : ℝ, T ψ = (E : ℂ) • ψ}).topologicalClosure = ⊤

end ContinuousLinearMap
