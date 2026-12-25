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
public import QuantumInfo.Entropy.VonNeumann

/-!
# Multipartite quantum states

The basis of a composite quantum system is a dependent product of the local bases. To obtain
the reduced state on a subset of parties, split the product into the retained and discarded
factors and take a partial trace using Physlib's `MState.traceRight`.

*Reference:* [Physlib's quantum information library](https://github.com/leanprover-community/physlib).
-/

@[expose] public section

namespace Multipartite

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

/-- The reduced state on the parties in `A`, obtained by tracing out the other parties. -/
def marginal (ρ : MState (∀ i, d i)) (A : Finset ι) : MState (∀ i : A, d i.1) :=
  (ρ.relabel (Equiv.piEquivPiSubtypeProd (· ∈ A) d).symm).traceRight

/-- The von Neumann entropy of each subsystem of a multipartite state. -/
def entropyVector (ρ : MState (∀ i, d i)) : Finset ι → ℝ :=
  fun A ↦ Sᵥₙ (marginal ρ A)

/-- The matrix entries of a reduced state sum over the basis of the discarded subsystem. -/
@[category API, AMS 81 94]
theorem marginal_m_apply (ρ : MState (∀ i, d i)) (A : Finset ι)
    (x y : ∀ i : A, d i.1) :
    (marginal ρ A).m x y =
      ∑ z : ∀ i : {i // i ∉ A}, d i.1,
        ρ.m ((Equiv.piEquivPiSubtypeProd (· ∈ A) d).symm (x, z))
          ((Equiv.piEquivPiSubtypeProd (· ∈ A) d).symm (y, z)) := by
  rfl

/-- The entropy of the empty subsystem is zero. -/
@[simp, category API, AMS 81 94]
theorem entropyVector_empty (ρ : MState (∀ i, d i)) : entropyVector ρ ∅ = 0 := by
  exact Sᵥₙ_unit_zero _

/-- The entropy of the full subsystem is the entropy of the original state. -/
@[simp, category API, AMS 81 94]
theorem entropyVector_univ (ρ : MState (∀ i, d i)) : entropyVector ρ Finset.univ = Sᵥₙ ρ := by
  have : IsEmpty {i : ι // i ∉ (Finset.univ : Finset ι)} :=
    ⟨fun i ↦ i.property (Finset.mem_univ _)⟩
  let e : (∀ i : (Finset.univ : Finset ι), d i.1) ≃ (∀ i, d i) :=
    (Equiv.prodUnique _ _).symm.trans
      (Equiv.piEquivPiSubtypeProd (· ∈ (Finset.univ : Finset ι)) d).symm
  have h : marginal ρ Finset.univ = ρ.relabel e := by
    apply MState.ext_m
    ext x y
    rw [marginal_m_apply, MState.relabel_m, Matrix.submatrix_apply, Fintype.sum_unique]
    simp [e]
  rw [entropyVector, h, Sᵥₙ_relabel]

/-- The entropy of a pure state on the full subsystem is zero. -/
@[simp, category API, AMS 81 94]
theorem entropyVector_pure_univ (ψ : Ket (∀ i, d i)) :
    entropyVector (MState.pure ψ) Finset.univ = 0 := by
  rw [entropyVector_univ, Sᵥₙ_of_pure_zero]

/-- Every subsystem entropy is nonnegative. -/
@[category API, AMS 81 94]
theorem entropyVector_nonneg (ρ : MState (∀ i, d i)) (A : Finset ι) :
    0 ≤ entropyVector ρ A := Sᵥₙ_nonneg _

/-- When each local basis has one element, all subsystem entropies are zero. -/
@[category API, AMS 81 94]
theorem entropyVector_eq_zero_of_unique [∀ i, Unique (d i)] (ρ : MState (∀ i, d i)) :
    entropyVector ρ = 0 := by
  funext A
  exact Sᵥₙ_unit_zero _

end

end Multipartite
