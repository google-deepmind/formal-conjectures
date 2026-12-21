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
import Std

/-! Pairing coordinates takes a binary step to a ternary step.
The counting and asymptotic arguments are separate. -/
namespace PairLift

abbrev T := Fin 3
def binary (t : T) : Prop := t = 0 ∨ t = 1

theorem step (x y d e : T) :
    (x + d) + (y + e) = (x + y) + (d + e) ∧
    ((x + d) + d) + ((y + e) + e) = ((x + y) + (d + e)) + (d + e) := by
  revert x y d e
  decide

theorem zero (d e : T) : binary d → binary e → d + e = 0 → d = 0 ∧ e = 0 := by
  unfold binary
  revert d e
  decide

variable {ι : Type}
def plus (x d : ι → T) : ι → T := fun i => x i + d i

def Cap (A : (ι → T) → Prop) : Prop :=
  ∀ x d, A x → A (plus x d) → A (plus (plus x d) d) → ∀ i, d i = 0

theorem lift {A : (ι → T) → Prop} (h : Cap A) (x y d e : ι → T)
    (hd : ∀ i, binary (d i)) (he : ∀ i, binary (e i))
    (h0 : A (plus x y)) (h1 : A (plus (plus x d) (plus y e)))
    (h2 : A (plus (plus (plus x d) d) (plus (plus y e) e))) :
    ∀ i, d i = 0 ∧ e i = 0 := by
  have a : plus (plus x d) (plus y e) = plus (plus x y) (plus d e) :=
    funext fun i => (step (x i) (y i) (d i) (e i)).1
  have b : plus (plus (plus x d) d) (plus (plus y e) e) =
      plus (plus (plus x y) (plus d e)) (plus d e) :=
    funext fun i => (step (x i) (y i) (d i) (e i)).2
  rw [a] at h1
  rw [b] at h2
  intro i
  exact zero _ _ (hd i) (he i) (h _ _ h0 h1 h2 i)

#print axioms step
#print axioms zero
#print axioms lift
end PairLift
