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
public import FormalConjecturesFrontier.ForPhyslib.Multipartite

/-!
# The four-party quantum entropy cone

The quantum entropy cone is the closure of the vectors of von Neumann entropies of all
subsystems of mixed states, allowing arbitrary positive finite local dimensions. Strong
subadditivity and weak monotonicity define a polyhedral cone containing it. The two cones
coincide for at most three parties; whether they coincide for four parties is open.

Physlib uses natural logarithms for entropy. Changing the logarithm base scales all entropy
vectors by the same positive factor and does not affect the cone equality.

## References
* N. Pippenger, *The inequalities of quantum information theory*, IEEE Trans. Inform. Theory
  49 (2003), 773–789, [preprint](https://www.cs.ubc.ca/tr/2002/tr-2002-04).
* M. Christandl, B. Durhuus, and L. H. Wolff, *Tip of the quantum entropy cone*,
  [arXiv:2306.00199](https://arxiv.org/abs/2306.00199), equations (3) and (4).
* M. Berta, M. Fanizza, and T. C. Fraser, *The quantum entropy cone beyond strong sub-additivity*,
  [Hexagon:2612.02554v1](https://hexagonmath.org/2612.02554v1).
-/

@[expose] public section

namespace QuantumEntropyCone

/-- The closure of entropy vectors of quantum states over arbitrary positive finite local
dimensions. The coordinate of the empty subsystem is included for convenience. -/
noncomputable def quantumEntropyCone (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set (Finset ι → ℝ) :=
  closure {s | ∃ (d : ι → ℕ) (ρ : MState (∀ i, Fin (d i))),
    (∀ i, 0 < d i) ∧ s = Multipartite.entropyVector ρ}

/-- The cone defined by strong subadditivity and weak monotonicity, with zero entropy on
the empty subsystem. -/
def basicEntropyCone (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (Finset ι → ℝ) :=
  {s | s ∅ = 0 ∧ ∀ A B : Finset ι,
    s (A ∩ B) + s (A ∪ B) ≤ s A + s B ∧ s (A \ B) + s (B \ A) ≤ s A + s B}

/-- Weak monotonicity already implies nonnegativity of each entropy coordinate. -/
@[category API, AMS 81 94]
theorem nonneg_of_mem_basicEntropyCone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset ι → ℝ} (hs : s ∈ basicEntropyCone ι) (A : Finset ι) : 0 ≤ s A := by
  rcases hs with ⟨h₀, h⟩
  have hA := (h A A).2
  simp only [Finset.sdiff_self, h₀, zero_add] at hA
  linarith

/-- The zero vector is realized by taking all local dimensions to be one. -/
@[category test, AMS 81 94]
theorem zero_mem_quantumEntropyCone (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (0 : Finset ι → ℝ) ∈ quantumEntropyCone ι := by
  apply subset_closure
  refine ⟨fun _ ↦ 1, MState.uniform, fun _ ↦ Nat.one_pos, ?_⟩
  exact (Multipartite.entropyVector_eq_zero_of_unique _).symm

/-- Do strong subadditivity and weak monotonicity completely characterize the closed cone of
entropy vectors of four-party quantum states? -/
@[category research open, question, AMS 81 94]
theorem four_party_quantum_entropy_cone :
    quantumEntropyCone (Fin 4) = basicEntropyCone (Fin 4) := by
  sorry

end QuantumEntropyCone
