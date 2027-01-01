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
public import FormalConjecturesFrontier.ForPhyslib.Monitoring

/-!
# Planckian bound on quantum dynamical entropy

Cao conjectures a universal upper bound on the rate of the simplified CNT entropy for
single-observable monitoring in noncritical thermal many-body systems. The Gaussian
measurement scheme is treated in the paper. Here we state a concrete specialization of
the broader conjecture for the binary measurement in its Setup, with weak-time-step
scaling, on lattice spin systems with exponential thermal clustering.

* X. Cao, [Planckian bound on quantum dynamical entropy](https://arxiv.org/abs/2507.20914v5),
  equations (3), (4), (13), (16), and (20), and the discussion following equation (18).
-/

@[expose] public section

noncomputable section

namespace PlanckianEntropy

open CondensedMatter.QuasiLocal
open Monitoring

/-- Sites of the integer lattice in spatial dimension `d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- The local basis of the spin system at each site. -/
abbrev Spin (d q : ℕ) : Site d → Type := fun _ ↦ Fin q

/-- The box of side length `L+1` with lower corner zero. -/
def box (d L : ℕ) : Finset (Site d) :=
  Finset.univ.image (fun (x : Fin d → Fin (L + 1)) i ↦ ((x i).val : ℤ))

/-- The volume of a cubic box of side length $L+1$. -/
@[category API, AMS 5 82]
theorem box_card (d L : ℕ) : (box d L).card = (L + 1) ^ d := by
  have hinj : Function.Injective (fun (x : Fin d → Fin (L + 1)) i ↦
      ((x i).val : ℤ)) := by
    intro x y h
    funext i
    apply Fin.ext
    have hi : ((x i).val : ℤ) = ((y i).val : ℤ) := congrFun h i
    exact_mod_cast hi
  rw [box, Finset.card_image_of_injective _ hinj]
  simp

/-- Finite-range interactions with system-size-independent local strength. -/
def HasUniformLocalBounds {d q : ℕ} (I : Interaction (Spin d q)) : Prop :=
  ∃ (R : ℕ) (J : ℝ), 0 ≤ J ∧ ∀ L,
    let G := (SimpleGraph.integerLattice d).induce (box d L : Set (Site d))
    I.HasRange G R ∧ I.HasLocalStrengthBound (box d L) J

/-- The finite-volume Hamiltonian of an interaction as a Hermitian matrix. -/
def volumeOperator {d q : ℕ} (I : Interaction (Spin d q)) (L : ℕ) :
    HermitianMat (Cfg (Spin d q) (box d L)) ℂ :=
  ⟨I.hamiltonian (box d L), I.hamiltonian_isHermitian (box d L)⟩

open scoped Matrix.Norms.L2Operator in
/-- Uniform exponential clustering of Gibbs correlations of operators on separated
finite supports, with the distance measured in the integer lattice and with factors
for the support sizes and operator norms. This is a precise noncriticality hypothesis
in the spirit of equation (20). -/
def ExponentiallyClustered {d q : ℕ} [NeZero q]
    (I : Interaction (Spin d q)) (β : ℝ) : Prop :=
  ∃ C ξ : ℝ, 0 ≤ C ∧ 0 < ξ ∧
    ∀ (L r : ℕ) (X Y : Finset (Site d)) (hX : X ⊆ box d L) (hY : Y ⊆ box d L),
      (∀ x ∈ X, ∀ y ∈ Y, r ≤ ∑ i, (x i - y i).natAbs) →
      ∀ (A : Alg (Spin d q) X) (B : Alg (Spin d q) Y),
        let ρ := gibbsDensity (volumeOperator I L) β
        let A' := inclMat hX A
        let B' := inclMat hY B
        ‖(ρ.m * A' * B').trace - (ρ.m * A').trace * (ρ.m * B').trace‖ ≤
          C * X.card * Y.card * ‖A‖ * ‖B‖ * Real.exp (-(r : ℝ) / ξ)

/-- The centered mesoscopic observable in a Gibbs state, normalized by the square
root of the number of sites, as in equation (13). -/
def mesoscopicObservable {d q : ℕ} [NeZero q] (H Q : Interaction (Spin d q))
    (β : ℝ) (L : ℕ) : HermitianMat (Cfg (Spin d q) (box d L)) ℂ :=
  let ρ := gibbsDensity (volumeOperator H L) β
  let A := volumeOperator Q L
  (Real.sqrt ((box d L).card : ℝ))⁻¹ • (A - ρ.exp_val A • 1)

/-- The monitored observable has mean zero in the initial Gibbs state. -/
@[category API, AMS 81 82]
theorem mesoscopicObservable_centered {d q : ℕ} [NeZero q]
    (H Q : Interaction (Spin d q)) (β : ℝ) (L : ℕ) :
    (gibbsDensity (volumeOperator H L) β).exp_val (mesoscopicObservable H Q β L) = 0 := by
  simp [mesoscopicObservable, MState.exp_val_smul, MState.exp_val_sub, MState.exp_val_one]

/-- The finite-volume CNT entropy after `n` periods of evolution and weak binary
monitoring of the same mesoscopic observable, each of duration `δ`. -/
def finiteEntropy {d q : ℕ} [NeZero q] (H Q : Interaction (Spin d q)) (β : ℝ)
    (L n : ℕ) (δ : ℝ) : ℝ :=
  let ρ := gibbsDensity (volumeOperator H L) β
  (binaryStep (volumeOperator H L) (mesoscopicObservable H Q β L) δ).cntEntropy ρ n

/-- A precise binary-monitoring instance of Cao's conjecture (4): a universal constant
bounds the product of the inverse temperature and the CNT entropy rate whenever the
thermodynamic-first, long-time continuous-monitoring rate exists. The local Hamiltonian
and monitored extensive observable have fixed range and strength, and thermal
correlations cluster exponentially. -/
@[category research open, AMS 81 82 94]
theorem planckian_bound_binary_monitoring :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (d q : ℕ) [NeZero q] (β : ℝ),
      0 < d → 0 < β → ∀ (H Q : Interaction (Spin d q)),
        HasUniformLocalBounds H → HasUniformLocalBounds Q → ExponentiallyClustered H β →
        ∀ s : ℝ, HasEntropyRate (finiteEntropy H Q β) s → β * s ≤ c := by
  sorry

end PlanckianEntropy
