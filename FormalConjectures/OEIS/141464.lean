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
# OEIS A141464

OEIS A141464 lists the numbers that cannot be written in the form
$4x^2 + 3 \cdot \frac{t(t + 1)}{2} + \frac{s(s + 1)}{2}$.
It is conjectured that this list is complete.

*References:*
- [OEIS A141464](https://oeis.org/A141464)
-/

@[expose] public section

namespace OeisA141464

/-- $n$ can be written as $4x^2 + 3 \cdot \text{triangular}(t) + \text{triangular}(s)$. -/
def IsRepresentable (n : ℕ) : Prop :=
  ∃ x t s : ℕ, n = 4 * x ^ 2 + 3 * (t * (t + 1) / 2) + (s * (s + 1) / 2)

/-- The known nonrepresentable numbers are all the nonrepresentable natural numbers. -/
@[category research open, AMS 11]
theorem nonrepresentable_complete :
    {n : ℕ | ¬ IsRepresentable n} = {2, 11, 27, 38, 86, 93, 188, 323} := by
  sorry

/-- Zero is representable as $4(0)^2 + 3 \cdot 0 + 0$. -/
@[category test, AMS 11]
theorem zero_representable : IsRepresentable 0 :=
  ⟨0, 0, 0, by norm_num⟩

end OeisA141464
