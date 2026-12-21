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
import Mathlib

/-! A conditional exclusion window for the integer difference in Hall's conjecture. -/

namespace Batch079

def center (m h : ℤ) := 8*m^4 + 12*m^2*h + 3*h^2

theorem identity (m h y : ℤ) :
    64*m^2*(y^2 - (m^2+h)^3) =
      (8*m*y - center m h) * (8*m*y + center m h) + h^3*(8*m^2+9*h) := by
  unfold center
  ring

theorem separation (a b r : ℤ) (ha : 0 ≤ a) (hne : a ≠ b) :
    b ≤ |(a-b)*(a+b) + r| + |r| := by
  have hh : 1 ≤ |a-b| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h' := neg_le_abs (a-b)
      omega
    · have h' := le_abs_self (a-b)
      omega
  have hmul := mul_le_mul_of_nonneg_right hh (abs_nonneg (a+b))
  have hs : b ≤ |(a-b)*(a+b)| := by
    rw [abs_mul]
    linarith [le_abs_self (a+b)]
  calc
    b ≤ |(a-b)*(a+b)| := hs
    _ = |(a-b)*(a+b) + r - r| := by rw [add_sub_cancel_right]
    _ ≤ _ := abs_sub _ _

theorem window (m h y : ℤ) (hm : 0 ≤ m) (hy : 0 ≤ y)
    (hne : 8*m*y ≠ center m h)
    (hw : 2*|h^3*(8*m^2+9*h)| ≤ center m h) :
    center m h ≤ 2*|64*m^2*(y^2 - (m^2+h)^3)| := by
  rw [identity]
  have hs := separation (8*m*y) (center m h) (h^3*(8*m^2+9*h)) (by positivity) hne
  linarith

#print axioms identity
#print axioms separation
#print axioms window
end Batch079
