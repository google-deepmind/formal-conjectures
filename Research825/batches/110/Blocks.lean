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
import FormalConjectures.Wikipedia.SkewesNumber

/-! Combining the three estimates in a block exclusion for the Skewes problem. -/

namespace Batch110

theorem block (x n : ℕ) (g a u : ℝ)
    (base : (Nat.primeCounting x : ℝ) + g ≤ Real.logIntegral (x : ℝ))
    (growth : Real.logIntegral (x : ℝ) + a ≤ Real.logIntegral (n : ℝ))
    (count : (Nat.primeCounting n : ℝ) ≤ (Nat.primeCounting x : ℝ) + u)
    (budget : u ≤ g + a) :
    (Nat.primeCounting n : ℝ) ≤ Real.logIntegral (n : ℝ) := by
  linarith

#print axioms block
end Batch110
