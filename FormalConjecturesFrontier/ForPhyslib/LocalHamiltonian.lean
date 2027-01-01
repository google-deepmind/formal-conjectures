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
public import PhyslibAlpha.CondensedMatter.QuasiLocal.Interaction
public import QuantumInfo.States.Mixed.MState

/-!
# Finite-range local Hamiltonians and spectral gaps

Physlib's quasi-local interaction API assigns each finite subset of sites a Hermitian matrix
and builds the Hamiltonian on a finite region by summing the operators tensored with identity.
The following predicates bound interaction range and local strength and characterize a unique
gapped ground state.

*Reference:* [Physlib](https://github.com/leanprover-community/physlib).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace CondensedMatter.QuasiLocal

variable {S : Type*} {Ω : S → Type*}

/-- Every nonzero interaction term supported inside the region has diameter at most `R`
in the given graph on that region. The extended graph distance excludes interactions between
different connected components. -/
def Interaction.HasRange (I : Interaction Ω) {Λ : Finset S} (G : SimpleGraph Λ) (R : ℕ) :
    Prop :=
  ∀ X ∈ Λ.powerset, I.Φ X ≠ 0 →
    ∀ x y : Λ, x.1 ∈ X → y.1 ∈ X → G.edist x y ≤ R

/-- Two sites belonging to a nonzero finite-range interaction term are connected within
the domain graph. -/
@[category API, AMS 5 81 82]
theorem Interaction.HasRange.reachable_of_mem {I : Interaction Ω} {Λ : Finset S}
    {G : SimpleGraph Λ} {R : ℕ} (h : I.HasRange G R) {X : Finset S}
    (hX : X ∈ Λ.powerset) (hNZ : I.Φ X ≠ 0)
    {x y : Λ} (hx : x.1 ∈ X) (hy : y.1 ∈ X) : G.Reachable x y := by
  apply SimpleGraph.reachable_of_edist_ne_top
  intro htop
  have hle := h X hX hNZ x y hx hy
  simp [htop] at hle

variable [DecidableEq S] [∀ s, Fintype (Ω s)] [∀ s, DecidableEq (Ω s)]

open scoped Matrix.Norms.L2Operator in
/-- The sum of the Hilbert-space operator norms of interaction terms containing any given
site of `Λ` is at most `J`. Only terms supported in `Λ` contribute. -/
def Interaction.HasLocalStrengthBound (I : Interaction Ω) (Λ : Finset S) (J : ℝ) : Prop :=
  ∀ x : Λ, ∑ X : Λ.powerset, (if x.1 ∈ X.1 then ‖I.Φ X.1‖ else 0) ≤ J

end CondensedMatter.QuasiLocal

namespace Matrix

/-- For positive `γ`, the normalized ket `ψ` is a ground state of `H` with energy `E`
and has a one-dimensional ground space separated from its orthogonal complement by at
least `γ`.
The positive semidefinite condition means $H \ge E I + \gamma(I-|\psi\rangle\langle\psi|)$
as a matrix inequality. -/
def IsGappedGroundState {D : Type*} [Fintype D] [DecidableEq D]
    (H : Matrix D D ℂ) (ψ : Ket D) (γ : ℝ) : Prop :=
  ∃ E : ℝ, H *ᵥ ψ.vec = (E : ℂ) • ψ.vec ∧
    (H - (E : ℂ) • 1 - (γ : ℂ) • (1 - (MState.pure ψ).m)).PosSemidef

/-- A positive multiple of the projection onto the orthogonal complement of a pure state
has that state as its unique ground state, with gap equal to the scalar if the orthogonal
complement is nontrivial. -/
@[category API, AMS 81 82]
theorem isGappedGroundState_projector_compl {D : Type*} [Fintype D] [DecidableEq D]
    (ψ : Ket D) (γ : ℝ) :
    ((γ : ℂ) • (1 - (MState.pure ψ).m)).IsGappedGroundState ψ γ := by
  have hp : (MState.pure ψ).m *ᵥ ψ.vec = ψ.vec := by
    change Matrix.vecMulVec (ψ : D → ℂ) ((ψ : Bra D) : D → ℂ) *ᵥ ψ.vec = ψ.vec
    have hdot : ((ψ : Bra D) : D → ℂ) ⬝ᵥ ψ.vec = 1 :=
      (Braket.dot_eq_dotProduct (ψ : Bra D) ψ).symm.trans (Braket.dot_self_eq_one ψ)
    rw [Matrix.vecMulVec_mulVec, hdot]
    simp [Ket.coe_fun_eq]
  refine ⟨0, ?_, ?_⟩
  · rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hp]
    simp
  · simpa using (Matrix.PosSemidef.zero (n := D) (R := ℂ))

/-- A zero qubit Hamiltonian cannot satisfy a positive gap above a single ground state. -/
@[category test, AMS 81 82]
theorem not_isGappedGroundState_zero_qubit :
    ¬ (0 : Matrix (Fin 2) (Fin 2) ℂ).IsGappedGroundState (Ket.basis 0) 1 := by
  intro ⟨E, hE, hPos⟩
  have hE0 : E = 0 := by
    have h := congrFun hE 0
    simp [Ket.basis] at h
    exact_mod_cast h.symm
  have h := hPos.diag_nonneg (i := 1)
  norm_num [hE0, Ket.apply, Ket.basis, MState.pure_apply, Matrix.one_apply] at h

end Matrix
