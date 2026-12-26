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
# Mathoverflow 144080

Is $\liminf_{n \to \infty} |n \sin n| = 0$, where $n$ runs over the natural numbers?
Equivalently, does $n / \pi$ come within $o(1/n)$ of an integer for infinitely many $n$?
Dirichlet's approximation theorem gives the weaker bound $O(1/n)$.

*References:*
- [mathoverflow/144080](https://mathoverflow.net/questions/144080), asked by user
  [*Y.X*](https://mathoverflow.net/users/40932/y-x).
- [mathoverflow/52059](https://mathoverflow.net/questions/52059), the same question.
-/

@[expose] public section

namespace Mathoverflow144080

/-- Is the limit inferior of $|n \sin n|$ equal to zero? -/
@[category research open, question, AMS 11 40]
theorem mathoverflow_144080 :
    Filter.liminf (fun n : ℕ => |(n : ℝ) * Real.sin (n : ℝ)|) Filter.atTop = 0 := by
  sorry

end Mathoverflow144080
