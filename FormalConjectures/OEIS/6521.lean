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
# OEIS A006521

The sequence A006521 lists the positive integers $n$ such that $n$ divides $2^n + 1$.
Thomas Ordowski conjectured that if $n$ divides $2^n + 1$, then the quotient
$(2^n + 1) / n$ is squarefree.

*References:*
- [OEIS A006521](https://oeis.org/A006521)
-/

@[expose] public section

namespace OeisA006521

/-- If $n > 0$ divides $2^n + 1$, then $(2^n + 1) / n$ is squarefree. -/
@[category research open, AMS 11]
theorem quotient_squarefree :
    ∀ n : ℕ, 0 < n → n ∣ (2 ^ n + 1) → Squarefree ((2 ^ n + 1) / n) := by
  sorry

end OeisA006521
