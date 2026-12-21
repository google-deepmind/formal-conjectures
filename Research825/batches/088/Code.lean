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
import FormalConjectures.Wikipedia.LogRankConjecture

/-! Communication protocols from a fixed-length code for the distinct rows. -/

namespace Batch088

open LogRankConjecture

theorem row_protocol {X Y : Type} (k : ℕ) (enc : X → Fin k → Bool)
    (out : (Fin k → Bool) → Y → Bool) :
    ∃ P : Protocol X Y, P.eval = (fun x y => out (enc x) y) ∧ P.depth ≤ k + 1 := by
  induction k with
  | zero =>
    refine ⟨.sendRight (out Fin.elim0) Protocol.leaf, ?_, ?_⟩
    · funext x y
      have h : enc x = Fin.elim0 := by funext i; exact Fin.elim0 i
      rw [h]
      rfl
    · simp [Protocol.depth]
  | succ k ih =>
    have step (b : Bool) := ih (fun x i => enc x i.succ)
      (fun z => out (Fin.cases b z))
    choose next he hd using step
    refine ⟨.sendLeft (fun x => enc x 0) next, ?_, ?_⟩
    · funext x y
      change (next (enc x 0)).eval x y = _
      rw [he]
      have h : (Fin.cases (enc x 0) (fun i : Fin k => enc x i.succ) :
          Fin (k + 1) → Bool) = enc x := by
        funext i
        cases i using Fin.cases <;> simp
      exact congrArg (fun z => out z y) h
    · rw [Protocol.depth]
      have h₀ := hd false
      have h₁ := hd true
      omega

theorem coded_bound {X Y : Type} (k : ℕ) (f : X → Y → Bool)
    (enc : X → Fin k → Bool) (out : (Fin k → Bool) → Y → Bool)
    (h : ∀ x y, out (enc x) y = f x y) :
    detCommComplexity f ≤ k + 1 := by
  obtain ⟨P, he, hd⟩ := row_protocol k enc out
  unfold detCommComplexity
  exact Nat.sInf_le (show ∃ P : Protocol X Y, P.eval = f ∧ P.depth ≤ k + 1 from
    ⟨P, he.trans (funext fun x => funext (h x)), hd⟩)

#print axioms row_protocol
#print axioms coded_bound

end Batch088
