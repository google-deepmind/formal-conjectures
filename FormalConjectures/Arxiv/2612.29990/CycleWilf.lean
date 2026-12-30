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
# Nontrivial cycle-Wilf equivalence

Sergi Elizalde, Jeremy Quail and Puck Rombach,
*Cycle-avoidance in permutations*.

*References:*
- [arXiv:2612.29990v1, Question 7.1](https://arxiv.org/pdf/2612.29990v1#page=32)
-/

@[expose] public section

namespace Arxiv.«2612.29990»

/-- Keep the labels in the image of an increasing map. In cycle notation,
the successor of each kept label is the first kept label encountered after
at least one application of the permutation. -/
def CycleContains {n k : ℕ} (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin k)) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ i, ∃ t : ℕ, 0 < t ∧ π^[t] (f i) = f (σ i) ∧
    ∀ j : ℕ, 0 < j → j < t → π^[j] (f i) ∉ Set.range f

@[category test, AMS 5]
theorem keep_all {n : ℕ} (π : Equiv.Perm (Fin n)) : CycleContains π π := by
  refine ⟨id, strictMono_id, fun i ↦ ⟨1, by decide, rfl, ?_⟩⟩
  intro j hj hlt
  omega

/-- Question 7.1. Are there cycle-Wilf equivalent patterns unrelated by inverse
and reverse-complement symmetries? Reverse-complement is conjugation by the order reversal.
Equal avoidance counts force equal pattern lengths by the first index where
the avoidance count is smaller than the factorial. -/
@[category research open, question, AMS 5]
theorem nontrivial_equivalence :
    ∃ k : ℕ, 0 < k ∧ ∃ σ τ : Equiv.Perm (Fin k),
      (∀ n : ℕ, {π : Equiv.Perm (Fin n) | ¬ CycleContains π σ}.ncard =
        {π : Equiv.Perm (Fin n) | ¬ CycleContains π τ}.ncard) ∧
      τ ≠ σ ∧ τ ≠ σ⁻¹ ∧ τ ≠ Fin.revPerm * σ * Fin.revPerm ∧
      τ ≠ Fin.revPerm * σ⁻¹ * Fin.revPerm := by
  sorry

end Arxiv.«2612.29990»
