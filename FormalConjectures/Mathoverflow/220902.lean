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
# Mathoverflow 220902: Primes of the form an odd square minus an odd power of two

This file asks whether there are infinitely many primes of the form
$(2m+1)^2 - 2^{2s+1}$ with integers $m, s \ge 1$. The asker clarified that only positive prime
values are counted.

*References:*
- [mathoverflow/220902](https://mathoverflow.net/questions/220902).
- Asked by [*few_reps*](https://mathoverflow.net/users/39552/few-reps).
-/

@[expose] public section

namespace Mathoverflow220902

/-- Are there infinitely many primes $p$ of the form $p = (2m+1)^2 - 2^{2s+1}$, where
$m, s \ge 1$ are integers? -/
@[category research open, question, AMS 11]
theorem mathoverflow_220902 :
    {p : ℕ | p.Prime ∧ ∃ m s : ℕ, 1 ≤ m ∧ 1 ≤ s ∧
      (p : ℤ) = (2 * (m : ℤ) + 1) ^ 2 - 2 ^ (2 * s + 1)}.Infinite := by
  sorry

end Mathoverflow220902
