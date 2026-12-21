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

/-! Row 022. The finite-field construction of the hypothesis is on paper. -/
namespace ZhaoTrits

def Digits : Nat → Nat → Prop
  | 0, x => x = 0
  | n+1, x => x % 13 ≤ 2 ∧ Digits n (x / 13)

def diff : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, x, y => ((x%13 + 2*(y%13))%3) :: diff n (x/13) (y/13)

/-- Read the difference x-y over the trits, including a separate two-term case. -/
theorem recover {n x y z u v w : Nat}
    (hx : Digits n x) (hy : Digits n y) (hz : Digits n z)
    (hu : Digits n u) (hv : Digits n v) (hw : Digits n w)
    (eq : x + 2*y + 3*z = u + 2*v + 3*w ∨ x + v = u + y) :
    diff n x y = diff n u v := by
  induction n generalizing x y z u v w with
  | zero => rfl
  | succ n ih =>
    rw [Digits] at hx hy hz hu hv hw
    rw [diff, diff]
    have h : (x%13 + 2*(y%13) + 3*(z%13) = u%13 + 2*(v%13) + 3*(w%13) ∧
        x/13 + 2*(y/13) + 3*(z/13) = u/13 + 2*(v/13) + 3*(w/13)) ∨
        (x%13 + v%13 = u%13 + y%13 ∧ x/13 + v/13 = u/13 + y/13) := by
      rcases eq with h | h
      · left; omega
      · right; omega
    have e : (x%13 + 2*(y%13))%3 = (u%13 + 2*(v%13))%3 := by
      rcases h with h | h <;> omega
    rw [e, ih hx.2 hy.2 hz.2 hu.2 hv.2 hw.2 (h.imp And.right And.right)]

def Sidon (n : Nat) (A : Nat → Prop) : Prop :=
  ∀ x y u v, A x → A y → A u → A v → diff n x y = diff n u v →
    (x = u ∧ y = v) ∨ (x = y ∧ u = v)

def weight (x y z a : Nat) : Nat :=
  (if x = a then 1 else 0) + (if y = a then 2 else 0) + (if z = a then 3 else 0)

theorem zhao {n : Nat} {A : Nat → Prop} (digits : ∀ x, A x → Digits n x)
    (sidon : Sidon n A) {x y z u v w : Nat}
    (hx : A x) (hy : A y) (hz : A z) (hu : A u) (hv : A v) (hw : A w)
    (eq : x + 2*y + 3*z = u + 2*v + 3*w) :
    ∀ a : Nat, weight x y z a = weight u v w a := by
  intro a
  have t := recover (digits _ hx) (digits _ hy) (digits _ hz)
    (digits _ hu) (digits _ hv) (digits _ hw) (.inl eq)
  rcases sidon x y u v hx hy hu hv t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [show z = w by omega]
  · have s := recover (digits _ hx) (digits _ hu) (digits _ hz)
      (digits _ hw) (digits _ hz) (digits _ hw) (.inr (by omega))
    rcases sidon x u w z hx hu hw hz s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · unfold weight
      split <;> split <;> omega
    · rfl

#print axioms recover
#print axioms zhao
end ZhaoTrits
