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
# OEIS A249836

Numbers $n$ for which $\tan(n) > n$.

It is an open problem whether $\tan(n) > n$ for infinitely many integers $n$. This sequence lists
the integers $n > 0$ such that $\tan(n) > n$.

*References:*
- [OEIS A249836](https://oeis.org/A249836)
-/

@[expose] public section

namespace OeisA249836

open Real

/-- The set of positive integers $n$ such that $\tan(n) > n$ is infinite. -/
@[category research open, AMS 11 33]
theorem infinite_tan_gt : Set.Infinite {n : ℕ | 0 < n ∧ (n : ℝ) < tan (n : ℝ)} := by
  sorry

end OeisA249836
