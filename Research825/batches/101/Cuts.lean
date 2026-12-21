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

/-! Numerical implications of the separately checked Ramsey incidence bounds. -/
namespace Batch101
theorem circulant (deletions additions special : Nat)
    (h : 43 ≤ 3 * deletions + special) (j : 9 * special ≤ 22 * additions) :
    15 ≤ deletions + additions := by omega

theorem paley (red blue : Nat) (r : 8 ≤ red)
    (h : red ≤ 9 → blue ≤ 1 + 5) (k : blue ≤ 9 → red ≤ 1 + 5) :
    20 ≤ red + blue := by omega

#print axioms circulant
#print axioms paley
end Batch101
