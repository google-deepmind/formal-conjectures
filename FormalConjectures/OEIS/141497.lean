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
# OEIS A141497

A141497 lists the numbers that cannot be written as $2x^2 + 4 \cdot \text{tri}(t) + 5 \cdot \text{tri}(s)$,
where $\text{tri}(k) = k(k+1)/2$. It is conjectured that the list of non-representable numbers
is complete.

*References:*
- [OEIS A141497](https://oeis.org/A141497)
-/

@[expose] public section

namespace OeisA141497

/-- $n$ is representable if $n = 2x^2 + 4 \cdot \frac{t(t+1)}{2} + 5 \cdot \frac{s(s+1)}{2}$
for some $x, t, s \in \mathbb{N}$. -/
def IsRepresentable (n : ℕ) : Prop :=
  ∃ x t s : ℕ, n = 2 * x ^ 2 + 4 * (t * (t + 1) / 2) + 5 * (s * (s + 1) / 2)

/-- The list of numbers that are not representable as $2x^2 + 4 \cdot \text{tri}(t) + 5 \cdot \text{tri}(s)$. -/
@[category research open, AMS 11]
theorem nonrepresentable_complete :
    {n : ℕ | ¬ IsRepresentable n} =
      {1, 3, 10, 16, 28, 43, 46, 85, 169, 175, 211, 223} := by
  sorry

/-- Zero is representable as $2(0)^2 + 4(0) + 5(0) = 0$. -/
@[category test, AMS 11]
theorem zero_representable : IsRepresentable 0 :=
  ⟨0, 0, 0, rfl⟩

end OeisA141497
