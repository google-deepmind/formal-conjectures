/-
Copyright 2025 The Formal Conjectures Authors.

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
# Mathoverflow 258097

Let $H_n = 1 + \frac{1}{2} + \dots + \frac{1}{n}$ be the $n$-th harmonic number. Are there
infinitely many positive integers $n$ such that the fractional part of $H_n$ is less than
$\frac{1}{n^2}$?

*References:*
- [mathoverflow/258097](https://mathoverflow.net/questions/258097), asked by user
  [*math110*](https://mathoverflow.net/users/38620/math110).
-/

@[expose] public section

namespace Mathoverflow258097

/-- Are there infinitely many $n \ge 1$ for which $\{H_n\} < \frac{1}{n^2}$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_258097 :
    {n : ℕ | 1 ≤ n ∧ Int.fract (harmonic n : ℝ) < 1 / (n : ℝ) ^ 2}.Infinite := by
  sorry

end Mathoverflow258097
