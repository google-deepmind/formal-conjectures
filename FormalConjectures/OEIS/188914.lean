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
# OEIS A188914

The sequence $a(n) = n \cdot n! + 1$. It is conjectured that all numbers of the form
$n \cdot n! + 1$ are squarefree for $n > 0$.

*References:*
- [OEIS A188914](https://oeis.org/A188914)
-/

@[expose] public section

namespace OeisA188914

/-- Every number of the form $n \cdot n! + 1$ is squarefree for $n > 0$. -/
@[category research open, AMS 11]
theorem squarefree_n_mul_factorial_add_one : ∀ n : ℕ, 0 < n → Squarefree (n * n.factorial + 1) := by
  sorry

end OeisA188914
