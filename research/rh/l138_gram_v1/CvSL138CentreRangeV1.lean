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

import CvSL138CentreFastV1
import CvSL138AllowanceRangeV1

namespace AEGIS.CvSL138CentreFastV1
open AEGIS.CvSL138IntegerCheckV1
open AEGIS.CvSL138AllowanceRangeV1 (checkRange range_sound)

def atPosition (E : Fin 719 → Fin 719 → Entry) (i j : ℕ) : Bool :=
  if hi : i < 719 then
    if hj : j < 719 then checkPair E ⟨i, hi⟩ ⟨j, hj⟩ else false
  else false

def upperRow (E : Fin 719 → Fin 719 → Entry) (i : ℕ) : Bool :=
  checkRange (atPosition E i) i (719 - i)

/-- Adjacent subproofs can be assembled without rerunning either evaluator. -/
theorem joinRanges {f : ℕ → Bool} {i n m : ℕ}
    (h₁ : checkRange f i n = true)
    (h₂ : checkRange f (i + n) m = true) :
    checkRange f i (n + m) = true := by
  have hh : (checkRange f i n && checkRange f (i + n) m) = true :=
    by simp [h₁, h₂]
  simpa only [checkRange, ← List.all_append, List.range'_append_1] using hh

theorem upper_of_range {E : Fin 719 → Fin 719 → Entry}
    (h : checkRange (upperRow E) 0 719 = true) (i j : Fin 719)
    (hij : i ≤ j) : checkPair E i j = true := by
  have hi := range_sound h (Nat.zero_le i.val) i.isLt
  unfold upperRow at hi
  have h' := range_sound hi (show i.val ≤ j.val from hij) (by omega)
  simpa only [atPosition, dif_pos i.isLt, dif_pos j.isLt] using h'

#print axioms joinRanges
#print axioms upper_of_range
end AEGIS.CvSL138CentreFastV1
