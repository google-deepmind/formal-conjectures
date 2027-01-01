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

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Newtonian gravitating particles

Configurations and global classical solutions of the Newtonian $n$-body equations in
three-dimensional Euclidean space, with gravitational constant $1$.

*Reference:* B. Simon, *Fifteen problems in mathematical physics*,
[equation (1.1)](https://math.caltech.edu/SimonPapers/R27.pdf#page=2).
-/

@[expose] public section

open scoped BigOperators

namespace NewtonianGravity

/-- Positions or velocities of particles indexed by `ι` in three-dimensional Euclidean space. -/
abbrev Configuration (ι : Type*) := ι → EuclideanSpace ℝ (Fin 3)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The acceleration of each particle due to the gravitational attraction of the other particles.
The expression gives the physical acceleration on configurations with pairwise distinct positions. -/
noncomputable def acceleration (m : ι → ℝ) (q : Configuration ι) : Configuration ι :=
  fun i ↦ ∑ j ∈ Finset.univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i)

/-- Position and velocity trajectories satisfy Newton's equations without collisions at every
real time. The masses are supplied as a parameter. -/
def IsGlobalSolution (m : ι → ℝ) (q v : ℝ → Configuration ι) : Prop :=
  ∀ t : ℝ, Function.Injective (q t) ∧ HasDerivAt q (v t) t ∧
    HasDerivAt v (acceleration m (q t)) t

/-- A particle with no other particles to interact with has zero acceleration. -/
theorem acceleration_eq_zero_of_subsingleton [Subsingleton ι] (m : ι → ℝ)
    (q : Configuration ι) : acceleration m q = 0 := by
  funext i
  have h : Finset.univ.erase i = ∅ := by
    ext j
    simp [Subsingleton.elim j i]
  simp [acceleration, h]

/-- A single particle travels at constant velocity for all time. -/
theorem isGlobalSolution_of_subsingleton [Subsingleton ι] (m : ι → ℝ)
    (q₀ v₀ : Configuration ι) :
    IsGlobalSolution m (fun t ↦ q₀ + t • v₀) (fun _ ↦ v₀) := by
  intro t
  refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, ?_, ?_⟩
  · apply HasDerivAt.const_add
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const v₀
  · rw [acceleration_eq_zero_of_subsingleton]
    exact hasDerivAt_const t v₀

end NewtonianGravity
