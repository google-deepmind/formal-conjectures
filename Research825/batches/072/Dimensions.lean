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
import FormalConjectures.Wikipedia.EulerBrick

/-! Restriction of Euler hyperbricks along coordinate inclusions. -/

namespace Batch072

open EulerBrick

def HasBrick (n : ℕ) : Prop := ∃ s : Fin n → ℕ+, IsEulerHyperBrick n s

theorem restrictSides {m n : ℕ} (h : m ≤ n) (hn : HasBrick n) : HasBrick m := by
  obtain ⟨s, hs⟩ := hn
  let f : Fin m → Fin n := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
  refine ⟨fun i => s (f i), ?_⟩
  intro i j hij
  have hd : f i ≠ f j := by
    intro e
    have hv : (f i).val = (f j).val := congrArg (fun x : Fin n => x.val) e
    exact hij (Fin.ext hv)
  exact hs hd

theorem unbounded_iff :
    (∀ n > 3, ∃ s : Fin n → ℕ+, IsEulerHyperBrick n s) ↔
    (∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ HasBrick n) := by
  constructor
  · intro h m
    exact ⟨m + 4, by omega, h (m + 4) (by omega)⟩
  · intro h m _
    obtain ⟨n, hmn, hn⟩ := h m
    exact restrictSides hmn hn

theorem four_required (h : ∀ n > 3, ∃ s : Fin n → ℕ+, IsEulerHyperBrick n s) :
    ∃ s : Fin 4 → ℕ+, IsEulerHyperBrick 4 s := h 4 (by decide)

#print axioms restrictSides
#print axioms unbounded_iff
#print axioms four_required
end Batch072
