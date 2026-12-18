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

/-!
# Inverse limits and dynamical systems

W. T. Ingram, Chapter 33 in E. Pearl (ed.), *Open Problems in Topology II*,
Elsevier, 2007, pp. 289–301. We use the height parameter of p. 294 for
Problem 641 and the slope parameter of the rescaled cores on p. 295 for Problem 642.
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter33

open ContinuumTheory Set Topology TopologicalSpace

/-- Zero span means every subcontinuum with equal coordinate projections
meets the diagonal. Indeed, the distance between the two coordinates attains
its minimum on a compact set. -/
def SpanZero (X : Type) [TopologicalSpace X] : Prop :=
  ∀ C : Set (X × X), IsSubcontinuum C → Prod.fst '' C = Prod.snd '' C →
    ∃ x : X, (x, x) ∈ C

/-- The inverse limit with the single bonding function $f$.
Writing the equations in the reals lets us use the formulas directly. -/
abbrev IntervalLimit (f : ℝ → ℝ) :=
  {x : ℕ → unitInterval // ∀ n, (x n : ℝ) = f (x (n + 1))}

/-- The tent of height $s$ has absolute slope $2s$. -/
abbrev TentLimit (s : ℝ) := IntervalLimit (fun t ↦ 2 * s * min t (1 - t))

/-- The rescaled tent core with absolute slope $s$ and turning point $1-1/s$. -/
noncomputable def coreMap (s x : ℝ) : ℝ := min (s * x + 2 - s) (s - s * x)

/-- The omega-limit set of the turning point is the entire unit interval. -/
def FullOmega (s : ℝ) : Prop :=
  (⋂ n : ℕ, closure {y : ℝ | ∃ k : ℕ, n ≤ k ∧ (coreMap s)^[k] (1 - 1 / s) = y}) = Icc 0 1

/-- Problem 642 (Raines, Problem 5). If the turning point has full omega-limit
set, does every composant contain a copy of every tent core inverse limit?
At slope one the unscaled core has collapsed to a point, so it adds no condition. -/
@[category research open, question, AMS 37 54]
theorem problem_642 :
    ∀ s ∈ Ioc (1 : ℝ) 2, FullOmega s →
      ∀ C ∈ composants (IntervalLimit (coreMap s)), ∀ t ∈ Ioc (1 : ℝ) 2,
        ∃ f : IntervalLimit (coreMap t) → C, IsEmbedding f := by
  sorry

/-- A permutation of $n+1$ equally spaced knots, extended by linear interpolation. -/
def IsPermutationMap (f : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))), 0 < n ∧
    ∀ i : Fin n, ∀ t ∈ Icc (0 : ℝ) 1,
      f (((i.val : ℝ) + t) / n) =
        ((1 - t) * (σ i.castSucc).val + t * (σ i.succ).val) / n

/-- Problem 647 (Problem 10). Do inverse limits of permutation maps always have
the property of Kelley? We use the equivalent sequential formulation for
compact metric spaces. -/
@[category research open, question, AMS 54]
theorem problem_647 :
    ∀ f : ℝ → ℝ, IsPermutationMap f → HasKelley (IntervalLimit f) := by
  sorry

/-- The inverse limit of a single set-valued bonding function. -/
abbrev SetValuedLimit (f : unitInterval → Set unitInterval) :=
  {x : ℕ → unitInterval // ∀ n, x n ∈ f (x (n + 1))}

end OpenProblemsInTopologyII.Chapter33
