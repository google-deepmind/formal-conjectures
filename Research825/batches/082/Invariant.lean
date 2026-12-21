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
import FormalConjectures.Wikipedia.InvariantSubspaceProblem

/-! Transport a pointwise obstruction to the catalog subspace structure. -/

namespace Batch082

open InvariantSubspaceProblem

variable {H : Type*} [NormedAddCommGroup H] [Module ℂ H]

theorem obstruction_iff (T : H →L[ℂ] H) :
    (∀ M : Submodule ℂ H, IsClosed (M : Set H) →
      (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤) ↔ ¬ Nonempty (ClosedInvariantSubspace T) := by
  constructor
  · rintro h ⟨W⟩
    have hs : ∀ x ∈ W.toSubspace, T x ∈ W.toSubspace := by
      intro x hx
      exact W.is_fixed (show T x ∈ W.toSubspace.map T.toLinearMap from ⟨x, hx, rfl⟩)
    exact (h W.toSubspace W.is_closed hs).elim W.ne_bot W.ne_top
  · intro hn M hc hT
    by_cases h0 : M = ⊥
    · exact Or.inl h0
    by_cases h1 : M = ⊤
    · exact Or.inr h1
    exfalso
    apply hn
    refine ⟨⟨M, h0, h1, hc, ?_⟩⟩
    rintro y ⟨x, hx, rfl⟩
    exact hT x hx

theorem transport (h : ∃ T : H →L[ℂ] H, ∀ M : Submodule ℂ H,
    IsClosed (M : Set H) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤) :
    ¬ (∀ T : H →L[ℂ] H, Nonempty (ClosedInvariantSubspace T)) := by
  obtain ⟨T, ht⟩ := h
  exact fun hp => (obstruction_iff T).mp ht (hp T)

#print axioms obstruction_iff
#print axioms transport

end Batch082
