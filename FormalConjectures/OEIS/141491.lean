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
# OEIS A141491

A141491 lists the numbers not of the form $5x^2 + 3T_t + 2T_s$, where $T_n = n(n+1)/2$
is the $n$-th triangular number. It is conjectured that this list is complete.

*References:*
- [OEIS A141491](https://oeis.org/A141491)
-/

@[expose] public section

namespace OeisA141491

/-- $n$ is representable as $5x^2 + 3T_t + 2T_s$. -/
def IsRepresentable (n : ℕ) : Prop :=
  ∃ x t s : ℕ, n = 5 * x ^ 2 + 3 * (t * (t + 1) / 2) + 2 * (s * (s + 1) / 2)

/-- The numbers not representable by the form $5x^2 + 3T_t + 2T_s$. -/
@[category research open, AMS 11]
theorem nonrepresentable_complete :
    {n : ℕ | ¬ IsRepresentable n} =
      {1, 4, 13, 19, 27, 46, 73, 97, 111, 123, 151, 168} := by
  sorry

/-- Zero is representable as $5(0)^2 + 3T_0 + 2T_0$. -/
@[category test, AMS 11]
theorem zero_representable : IsRepresentable 0 :=
  ⟨0, 0, 0, by decide⟩

end OeisA141491
