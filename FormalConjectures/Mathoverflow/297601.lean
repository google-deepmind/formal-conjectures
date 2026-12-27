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
# Mathoverflow 297601: Is every positive integer a difference of two perfect powers?

Is every positive integer the difference of two perfect powers, that is, of the form
$r^i - s^j$ with $r, s \geq 1$ and $i, j \geq 2$?

Every positive integer not congruent to $2 \pmod 4$ is a difference of two squares, so only
integers congruent to $2 \pmod 4$ are in doubt. For instance $1 = 3^2 - 2^3$, $2 = 3^3 - 5^2$ and
$8 = 2^4 - 2^3$, while no representation of $6$ is known. It is a well-known open problem whether
$6$ is a difference of two perfect powers; OEIS A074981 lists the conjectured positive integers
that are not such differences, starting $6, 14, 34, 42, 50$.

*References:*
- [mathoverflow/297601](https://mathoverflow.net/questions/297601).
- [OEIS A074981](https://oeis.org/A074981)
-/

@[expose] public section

namespace Mathoverflow297601

/-- Is every positive integer the difference $r^i - s^j$ of two perfect powers, with positive
bases $r, s$ and exponents $i, j \geq 2$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_297601 :
    ∀ n : ℕ, 0 < n →
      ∃ r s i j : ℕ, 0 < r ∧ 0 < s ∧ 1 < i ∧ 1 < j ∧ s ^ j + n = r ^ i := by
  sorry

end Mathoverflow297601
