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
public import FormalConjecturesFrontier.ForPhyslib.LocalHamiltonian
public import FormalConjecturesFrontier.ForPhyslib.Multipartite

/-!
# Three-dimensional entanglement area law

A unique ground state of a finite-range quantum spin Hamiltonian on a three-dimensional
lattice with a uniform spectral gap is conjectured to obey a von Neumann entropy area law.

* [Open Quantum Problems, PB1](https://openquantumproblems.com/np/PB1).
* J. Eisert, M. Cramer, and M. B. Plenio,
  [Area laws for the entanglement entropy](https://arxiv.org/abs/0808.3773).
* T. Kuwahara, [The Rényi area law conjecture is false below $\alpha=1$ in high
  dimensions](https://arxiv.org/abs/2610.15199), Section I.
-/

@[expose] public section

namespace EntanglementAreaLaw

open CondensedMatter.QuasiLocal

/-- For fixed local spin dimension, interaction range and strength, and a positive lower
bound on the full-system gap, the von Neumann entropy of every subsystem of a unique
ground state is bounded by a uniform constant times the number of edges crossing the
cut in the finite induced cubic-lattice graph. -/
@[category research open, AMS 81 82 94]
theorem three_dimensional_area_law (q R : ℕ) (hq : 0 < q) (J γ : ℝ)
    (hJ : 0 < J) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Finset (Fin 3 → ℤ))
      (I : Interaction (fun _ : Fin 3 → ℤ ↦ Fin q))
      (ψ : Ket (Cfg (fun _ : Fin 3 → ℤ ↦ Fin q) Λ))
      (A : Finset Λ),
      let G := (SimpleGraph.integerLattice 3).induce (Λ : Set (Fin 3 → ℤ))
      I.HasRange G R → I.HasLocalStrengthBound Λ J →
      (I.hamiltonian Λ).IsGappedGroundState ψ γ →
      Multipartite.entropyVector (MState.pure ψ) A ≤ C * (G.edgeBoundary A).card := by
  sorry

end EntanglementAreaLaw
