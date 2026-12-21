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
import FormalConjectures.Wikipedia.SquareRootSum

/-! Exact changes of inputs for the two square-root comparison predicates. -/

namespace Batch112
open PolyTime

theorem single (l : List ℕ) (t : ℕ) :
    squareRootSum l t = squareRootSumTwoSided l [t ^ 2] := by
  simp [squareRootSum, squareRootSumTwoSided, Real.sqrt_sq (Nat.cast_nonneg t)]

theorem padding (l r : List ℕ) :
    squareRootSumTwoSided (4 :: l) (1 :: 1 :: r) = squareRootSumTwoSided l r := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have e (x : ℝ) : 1 + (1 + x) = 2 + x := by ring
  simp [squareRootSumTwoSided, h, e]

#print axioms single
#print axioms padding
end Batch112
