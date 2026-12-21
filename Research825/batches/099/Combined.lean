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
import PCP4Undecidable
import Mathlib.Data.List.GetD

/- The following two definitions come from Formal Conjectures, Apache 2.0.
See the pinned module in 546.md and the project NOTICE. -/
namespace PostCorrespondenceProblem

def HasPCPSolution (pairs : List (List Bool × List Bool)) : Prop :=
  ∃ idx : List ℕ, idx ≠ [] ∧ (∀ i ∈ idx, i < pairs.length) ∧
    (idx.flatMap fun i => (pairs.getD i ([], [])).1) =
      (idx.flatMap fun i => (pairs.getD i ([], [])).2)

/-- Instance predicate for the Post correspondence problem restricted to lists of `n` word
pairs. -/
def HasFixedSizePCPSolution (n : ℕ) (pairs : List (List Bool × List Bool)) : Prop :=
  pairs.length = n ∧ HasPCPSolution pairs

end PostCorrespondenceProblem

/-! Transfer from the bounded-index predicate of Halava and Salo. -/
namespace Batch099
open PostCorrespondenceProblem

abbrev Tiles := List (List Bool × List Bool)

def boundedFour (ps : Tiles) : Prop :=
  ps.length = 4 ∧ ∃ js : List (Fin ps.length), js ≠ [] ∧
    js.flatMap (fun i => (ps.get i).1) = js.flatMap (fun i => (ps.get i).2)

theorem liftList (n : ℕ) (xs : List ℕ) (h : ∀ i ∈ xs, i < n) :
    ∃ ys : List (Fin n), ys.map Fin.val = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons i xs ih =>
    obtain ⟨ys, e⟩ := ih (fun j hj => h j ((List.mem_cons.mpr (Or.inr hj))))
    exact ⟨⟨i, h i List.mem_cons_self⟩ :: ys, by simp [e]⟩

theorem same : HasFixedSizePCPSolution 4 = boundedFour := by
  funext ps
  apply propext
  unfold HasFixedSizePCPSolution HasPCPSolution boundedFour
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨xs, ne, ok, e⟩
    obtain ⟨ys, rfl⟩ := liftList _ xs ok
    refine ⟨ys, fun h => ne (by rw [h]; rfl), ?_⟩
    simpa only [List.flatMap_map, List.getD_eq_get] using e
  · rintro ⟨ys, ne, e⟩
    refine ⟨ys.map Fin.val, fun h => ne (List.map_eq_nil_iff.mp h), ?_, ?_⟩
    · intro i hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact j.isLt
    · simpa only [List.flatMap_map, List.getD_eq_get] using e

theorem transfer (h : ¬ ComputablePred boundedFour) :
    ¬ ComputablePred (HasFixedSizePCPSolution 4) := by
  rw [same]
  exact h

theorem four_negative : ¬ ComputablePred (HasFixedSizePCPSolution 4) :=
  transfer PCP4.indexed_ordinary_four_solvable_not_computable

#print axioms four_negative
#print axioms liftList
#print axioms same
#print axioms transfer
end Batch099
