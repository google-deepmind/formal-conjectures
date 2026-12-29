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
# OEIS A141273

A141273 lists the numbers that cannot be written as $4x^2 + 4y^2 + t(t + 1)/2$.
It is conjectured that this list is complete.

*References:*
- [OEIS A141273](https://oeis.org/A141273)
-/

@[expose] public section

namespace OeisA141273

/-- $n$ can be written as $4x^2 + 4y^2$ plus a triangular number. -/
def IsRepresentable (n : ℕ) : Prop :=
  ∃ x y t : ℕ, n = 4 * x ^ 2 + 4 * y ^ 2 + t * (t + 1) / 2

/-- The known nonrepresentable numbers are all the nonrepresentable natural numbers. -/
@[category research open, AMS 11]
theorem nonrepresentable_complete :
    {n : ℕ | ¬ IsRepresentable n} =
      {2, 12, 13, 24, 27, 34, 54, 84, 112, 133, 162, 234, 237, 279, 342, 399, 652, 834, 864} := by
  sorry

/-- Zero is representable. -/
@[category test, AMS 11]
theorem zero_representable : IsRepresentable 0 := ⟨0, 0, 0, rfl⟩

end OeisA141273
