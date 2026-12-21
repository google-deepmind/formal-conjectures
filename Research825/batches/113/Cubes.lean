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
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Partial results for the integer three-cube problem. -/

namespace Batch113

open SumOfThreeCubes

theorem scale (n a : ℤ) (h : IsSumOfThreeCubes n) :
    IsSumOfThreeCubes (a ^ 3 * n) := by
  obtain ⟨x, y, z, rfl⟩ := h
  exact ⟨a * x, a * y, a * z, by ring⟩

theorem family (t : ℤ) :
    IsSumOfThreeCubes (t ^ 3 + 6 * t) :=
  ⟨t + 1, t - 1, -t, by ring⟩

theorem unbounded_two (B : ℤ) :
    ∃ x y z : ℤ, B < x ∧ 2 = x ^ 3 + y ^ 3 + z ^ 3 := by
  let t := |B| + 1
  refine ⟨1 + 6 * t ^ 3, 1 - 6 * t ^ 3, -6 * t ^ 2, ?_, by ring⟩
  have ht : 1 ≤ t := by unfold t; have := abs_nonneg B; omega
  have hb : B < t := by unfold t; have := le_abs_self B; omega
  nlinarith [mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ t ^ 2 - 1 by nlinarith)]

#print axioms scale
#print axioms family
#print axioms unbounded_two

end Batch113
