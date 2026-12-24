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

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

/-!
# States and pure states of unital $C^*$-algebras

This file defines the state space and pure state space of a unital $C^*$-algebra over $\mathbb{C}$
and establishes their basic convexity properties.
-/

namespace CStarAlgebra

variable {A : Type*} [CStarAlgebra A]

/-- States of a unital $C^*$-algebra: bounded linear functionals $\varphi$ with $\varphi(1) = 1$
and $\varphi(a^*a) \ge 0$. Positive functionals on $C^*$-algebras are automatically continuous,
so it is equivalent to define states as elements of `A →L[ℂ] ℂ`. -/
def stateSpace (A : Type*) [CStarAlgebra A] : Set (A →L[ℂ] ℂ) :=
  { f | f 1 = 1 ∧ ∀ a : A, 0 ≤ (f (star a * a)).re ∧ (f (star a * a)).im = 0 }

/-- Pure states are the extreme points of the state space. -/
noncomputable def pureStateSpace (A : Type*) [CStarAlgebra A] : Set (A →L[ℂ] ℂ) :=
  (stateSpace A).extremePoints ℝ

/-- The state space of a unital $C^*$-algebra is convex. -/
theorem stateSpace_convex : Convex ℝ (stateSpace A) := by
  rw [convex_iff_add_mem]
  intro f hf g hg a b ha hb hab
  obtain ⟨hf1, hfpos⟩ := hf
  obtain ⟨hg1, hgpos⟩ := hg
  constructor
  · simp [hf1, hg1]
    exact_mod_cast hab
  · intro x
    have hf' := hfpos x
    have hg' := hgpos x
    constructor
    · have hre : ((a • f + b • g) (star x * x)).re =
          a * (f (star x * x)).re + b * (g (star x * x)).re := by
        simp [Complex.add_re, Complex.mul_re]
      rw [hre]
      exact add_nonneg (mul_nonneg ha hf'.1) (mul_nonneg hb hg'.1)
    · have him : ((a • f + b • g) (star x * x)).im =
          a * (f (star x * x)).im + b * (g (star x * x)).im := by
        simp [Complex.add_im, Complex.mul_im]
      rw [him, hf'.2, hg'.2]
      simp

/-- Every pure state is a state. -/
theorem pureStateSpace_subset_stateSpace : pureStateSpace A ⊆ stateSpace A :=
  extremePoints_subset

end CStarAlgebra
