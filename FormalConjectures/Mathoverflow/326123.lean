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
# Mathoverflow 326123: Square-freeness of the integers in OEIS A006517

All known positive integers $n$ such that $n$ divides $2^n + 2$ are square-free. This file asks
whether this holds for every such $n$.

*References:*
- [mathoverflow/326123](https://mathoverflow.net/questions/326123).
- [OEIS A006517](https://oeis.org/A006517).
- Asked by [*W-t-P*](https://mathoverflow.net/users/47453/w-t-p).
-/

@[expose] public section

namespace Mathoverflow326123

/-- Is every positive integer $n$ dividing $2^n + 2$ square-free? -/
@[category research open, question, AMS 11]
theorem mathoverflow_326123 :
    ∀ n : ℕ, 0 < n → n ∣ 2 ^ n + 2 → Squarefree n := by
  sorry

end Mathoverflow326123
