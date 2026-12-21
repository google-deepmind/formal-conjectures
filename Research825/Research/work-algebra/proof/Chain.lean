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
import Basics

namespace E677

theorem splitBool {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => contradiction
  | true => exact ⟨rfl, h⟩

theorem pointwise (p : Nat → Bool) (n : Nat) (h : check p n = true) :
    ∀ x : Nat, x < n → p x = true := by
  induction n with
  | zero => intro x hx; exact absurd hx (Nat.not_lt_zero x)
  | succ n ih =>
    have step : p n = true ∧ check p n = true := splitBool h
    intro x hx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hlt | heq
    · exact ih step.2 x hlt
    · exact heq.symm ▸ step.1

/-- Concatenating two consecutive checked intervals preserves the assertion. -/
theorem appendChecked (n m : Nat) (p : Nat → Bool)
    (left : check p n = true)
    (right : check (fun i => p (n + i)) m = true) :
    check p (n + m) = true := by
  induction m with
  | zero => exact left
  | succ m ih =>
    have step : p (n + m) = true ∧ check (fun i => p (n + i)) m = true := splitBool right
    change (p (n + m) && check p (n + m)) = true
    rw [step.1, ih step.2]
    rfl

theorem finish (h : check allRow 377 = true) :
    ∀ x y : Fin 377, x = op y (op x (op (op y x) y)) := by
  intro x y
  have hy : allRow y.val = true := pointwise allRow 377 h y.val y.isLt
  have hv : test y.val x.val = true := pointwise (test y.val) 377 hy x.val x.isLt
  apply Fin.ext
  exact (Nat.eq_of_beq_eq_true hv).symm

theorem not255 :
    ¬ (∀ x : Fin 377, x = op (op (op x x) x) x) := by
  intro h
  let z : Fin 377 := ⟨0, by decide⟩
  have bad : (op (op (op z z) z) z).val = 50 := by
    unfold z
    decide +kernel
  exact (Nat.ne_of_lt (by decide : 0 < 50)) ((congrArg Fin.val (h z)).trans bad)

#print axioms appendChecked
#print axioms finish
#print axioms not255
end E677
