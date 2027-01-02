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
module

public import FormalConjecturesUtil

/-!
# OEIS A141463

A141463 lists the numbers that cannot be written as $2x^2 + 5y^2 + 4 \cdot \text{triangular}(t)$.
It is conjectured that the list of non-representable numbers is finite and complete.

*References:*
- [OEIS A141463](https://oeis.org/A141463)
-/

@[expose] public section

namespace OeisA141463

/-- $n$ is representable if $n = 2x^2 + 5y^2 + 4 \cdot \frac{t(t+1)}{2}$. -/
def IsRepresentable (n : ℕ) : Prop :=
  ∃ x y t : ℕ, n = 2 * x ^ 2 + 5 * y ^ 2 + 4 * (t * (t + 1) / 2)

/-- The numbers that cannot be represented in the given form are exactly 
the set {1, 3, 10, 15, 16, 21, 33, 39, 43, 66, 108, 109, 111, 126, 153, 195, 339, 1359}. -/
@[category research open, AMS 11]
theorem nonrepresentable_complete :
    {n : ℕ | ¬ IsRepresentable n} =
      {1, 3, 10, 15, 16, 21, 33, 39, 43, 66, 108, 109, 111, 126, 153, 195, 339, 1359} := by
  sorry

/-- Zero is representable as 2(0)^2 + 5(0)^2 + 4(0)(1)/2. -/
@[category test, AMS 11]
theorem zero_representable : IsRepresentable 0 := ⟨0, 0, 0, rfl⟩

/-- Seven is representable as 2(1)^2 + 5(1)^2 + 4(0)(1)/2 = 2 + 5 = 7. -/
@[category test, AMS 11]
theorem seven_representable : IsRepresentable 7 := by
  use 1, 1, 0
  simp

end OeisA141463
