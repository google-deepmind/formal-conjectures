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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.ENNReal.BigOperators

/-!
# The Moran process on graphs

In the birth-death Moran process, a vertex is chosen for reproduction with probability
proportional to its fitness. Its offspring replaces a uniformly chosen neighbor. Residents
have fitness $1$ and mutants have fitness $r$. Each type can have its own reproduction graph.

* [Melissourgos, Nikoletseas, Raptopoulos and Spirakis, *An extension of the Moran process using
  type-specific connection graphs*](https://arxiv.org/abs/1710.07365).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace MoranProcess

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- Probability that all vertices are mutant within `t` steps, starting from the mutant set `S`.
The first graph is used by residents and the second by mutants. An isolated parent leaves the
configuration unchanged. The fitness of a mutant is `r` (assumed positive in the Moran model). -/
noncomputable def fixationProbabilityWithin (resident mutant : SimpleGraph V) (r : ℝ≥0) :
    ℕ → Finset V → ℝ≥0∞
  | 0, S => if S = Finset.univ then 1 else 0
  | t + 1, S =>
    if S = Finset.univ then 1 else if S = ∅ then 0 else
      let fitness (v : V) : ℝ≥0∞ := if v ∈ S then r else 1
      (∑ v, fitness v *
        (let neighbors := Finset.univ.filter fun w ↦
          (if v ∈ S then mutant else resident).Adj v w
         if neighbors = ∅ then fixationProbabilityWithin resident mutant r t S else
           (∑ w ∈ neighbors, fixationProbabilityWithin resident mutant r t
              (if v ∈ S then insert w S else S.erase w)) / neighbors.card)) /
        (∑ v, fitness v)

/-- Probability of eventual fixation, as the supremum of the finite-time fixation probabilities. -/
noncomputable def fixationProbability (resident mutant : SimpleGraph V) (r : ℝ≥0)
    (S : Finset V) : ℝ≥0∞ :=
  ⨆ t, fixationProbabilityWithin resident mutant r t S

/-- Probability of fixation starting from a single mutant at a uniformly chosen vertex in a
nonempty population. -/
noncomputable def uniformFixationProbability (resident mutant : SimpleGraph V) (r : ℝ≥0) :
    ℝ≥0∞ :=
  (∑ v, fixationProbability resident mutant r {v}) / Fintype.card V

@[simp] theorem fixationProbabilityWithin_univ (resident mutant : SimpleGraph V) (r : ℝ≥0)
    (t : ℕ) : fixationProbabilityWithin resident mutant r t Finset.univ = 1 := by
  cases t <;> simp [fixationProbabilityWithin]

@[simp] theorem fixationProbabilityWithin_empty [Nonempty V] (resident mutant : SimpleGraph V)
    (r : ℝ≥0) (t : ℕ) : fixationProbabilityWithin resident mutant r t ∅ = 0 := by
  cases t <;> simp [fixationProbabilityWithin, Ne.symm Finset.univ_nonempty.ne_empty]

@[simp] theorem fixationProbability_univ (resident mutant : SimpleGraph V) (r : ℝ≥0) :
    fixationProbability resident mutant r Finset.univ = 1 := by
  simp [fixationProbability]

@[simp] theorem fixationProbability_empty [Nonempty V] (resident mutant : SimpleGraph V)
    (r : ℝ≥0) : fixationProbability resident mutant r ∅ = 0 := by
  simp [fixationProbability]

theorem fixationProbabilityWithin_le_one (resident mutant : SimpleGraph V) (r : ℝ≥0)
    (t : ℕ) (S : Finset V) : fixationProbabilityWithin resident mutant r t S ≤ 1 := by
  classical
  induction t generalizing S with
  | zero =>
    simp only [fixationProbabilityWithin]
    split <;> simp
  | succ t ih =>
    rw [fixationProbabilityWithin]
    split
    · rfl
    · split
      · exact zero_le_one
      · dsimp only
        apply (ENNReal.div_le_div_right ?_ _).trans ENNReal.div_self_le_one
        apply Finset.sum_le_sum
        intro v _
        apply mul_le_of_le_one_right'
        by_cases h : (Finset.univ.filter fun w ↦
            (if v ∈ S then mutant else resident).Adj v w) = ∅
        · rw [ite_eq_left h]
          exact ih _
        · rw [ite_eq_right h]
          apply (ENNReal.div_le_div_right ?_ _).trans ENNReal.div_self_le_one
          calc
            _ ≤ ∑ w ∈ Finset.univ.filter (fun w ↦
                (if v ∈ S then mutant else resident).Adj v w), (1 : ℝ≥0∞) :=
              Finset.sum_le_sum fun w _ ↦ ih _
            _ = _ := by simp

theorem fixationProbability_le_one (resident mutant : SimpleGraph V) (r : ℝ≥0) (S : Finset V) :
    fixationProbability resident mutant r S ≤ 1 :=
  iSup_le fun t ↦ fixationProbabilityWithin_le_one resident mutant r t S

theorem uniformFixationProbability_le_one (resident mutant : SimpleGraph V) (r : ℝ≥0) :
    uniformFixationProbability resident mutant r ≤ 1 := by
  unfold uniformFixationProbability
  apply (ENNReal.div_le_div_right ?_ _).trans ENNReal.div_self_le_one
  calc
    _ ≤ ∑ _ : V, (1 : ℝ≥0∞) := Finset.sum_le_sum fun v _ ↦
      fixationProbability_le_one resident mutant r {v}
    _ = _ := by simp

@[simp] theorem uniformFixationProbability_unique [Unique V] (resident mutant : SimpleGraph V)
    (r : ℝ≥0) : uniformFixationProbability resident mutant r = 1 := by
  simp only [uniformFixationProbability, Finset.singleton_eq_univ, fixationProbability_univ]
  simp

end MoranProcess
