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
# OEIS A141428

OEIS A141428 lists the natural numbers that are not of the form $x^2 + 5y^2 + 3 \frac{t(t+1)}{2}$.
It is conjectured that the provided set is the complete list of such numbers.

*References:*
- [OEIS A141428](https://oeis.org/A141428)
-/

@[expose] public section

namespace OeisA141428

/-- $n$ can be written as $x^2 + 5y^2 + 3 \times \text{triangular}(t)$. -/
def IsRepresentable (n : ℕ) : Prop :=
  ∃ x y t : ℕ, n = x ^ 2 + 5 * y ^ 2 + 3 * (t * (t + 1) / 2)

/-- The known nonrepresentable numbers are all the nonrepresentable natural numbers. -/
@[category research open, AMS 11]
theorem nonrepresentable_complete :
    {n : ℕ | ¬ IsRepresentable n} =
      {2, 11, 26, 37, 40, 53, 62, 142, 220, 425, 692} := by
  sorry

/-- Zero is representable ($0^2 + 5(0^2) + 3(0(1)/2) = 0$). -/
@[category test, AMS 11]
theorem zero_representable : IsRepresentable 0 :=
  ⟨0, 0, 0, by simp⟩

end OeisA141428
