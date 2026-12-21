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

/-! Row 012. Keep the carrier, family of subsets and progression predicate
arbitrary, using exactly the same ones on both sides. -/
namespace RedTransfer

variable {X S : Type} (mem : X → S → Prop) (ap : S → Nat → Prop)
  (r : Nat) (red : X → Bool)

def NoBadSet : Prop :=
  3 ≤ r ∧ ¬ ((∃ s, ap s 3 ∧ ∀ x, mem x s → red x = true) ∨
              (∃ s, ap s r ∧ ∀ x, mem x s → ¬ red x = true))

def colour (x : X) : Fin 2 := if red x then 0 else 1

def NoBadColouring (c : X → Fin 2) : Prop :=
  3 ≤ r ∧ ¬ ((∃ s, ap s 3 ∧ ∀ x, mem x s → c x = 0) ∨
              (∃ s, ap s r ∧ ∀ x, mem x s → c x = 1))

theorem transfer : NoBadSet mem ap r red ↔ NoBadColouring mem ap r (colour red) := by
  have zero (x : X) : colour red x = 0 ↔ red x = true := by
    cases h : red x <;> simp [colour, h]
  have one (x : X) : colour red x = 1 ↔ ¬ red x = true := by
    cases h : red x <;> simp [colour, h]
  simp only [NoBadSet, NoBadColouring, zero, one]

theorem fixedBoard (h : NoBadSet mem ap 177147 red) :
    NoBadColouring mem ap 177147 (colour red) :=
  (transfer mem ap 177147 red).mp h

#print axioms transfer
#print axioms fixedBoard
end RedTransfer
