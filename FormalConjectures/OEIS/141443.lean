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
# OEIS A141443

OEIS A141443 lists the numbers that cannot be written in the form $2x^2 + y^2 + 12 \cdot T_t$,
where $T_t = t(t+1)/2$ is the $t$-th triangular number. It is conjectured that the set
of such numbers is finite and known.

*References:*
- [OEIS A141443](https://oeis.org/A141443)
-/

@[expose] public section

namespace OeisA141443

/-- $n$ is representable as $2x^2 + y^2 + 12 \cdot T_t$ for $x, y, t \in \mathbb{N}$. -/
def IsRepresentable (n : ℕ) : Prop :=
  ∃ x y t : ℕ, n = 2 * x ^ 2 + y ^ 2 + 12 * (t * (t + 1) / 2)

/-- The known nonrepresentable numbers are all the nonrepresentable natural numbers. -/
@[category research open, AMS 11]
theorem nonrepresentable_complete :
    {n : ℕ | ¬ IsRepresentable n} = {5, 7, 10, 26, 35, 65, 92, 127, 322} := by
  sorry

/-- Zero is representable as $2(0)^2 + (0)^2 + 12 \cdot T_0 = 0$. -/
@[category test, AMS 11]
theorem zero_representable : IsRepresentable 0 := 
  ⟨0, 0, 0, by decide⟩

end OeisA141443
