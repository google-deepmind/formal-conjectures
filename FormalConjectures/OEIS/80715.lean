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
# OEIS A080715

The sequence A080715 lists the positive integers $k$ such that $d + k / d$ is prime
for every positive divisor $d$ of $k$. It is asked whether this sequence is infinite.

*References:*
- [OEIS A080715](https://oeis.org/A080715)
-/

@[expose] public section

namespace OeisA080715

/-- There are infinitely many positive integers $k$ such that $d + k / d$ is prime
for every positive divisor $d$ of $k$. -/
@[category research open, AMS 11]
theorem infinite_divisor_sum_prime :
    {k : ℕ | 0 < k ∧ ∀ d : ℕ, d ∣ k → Nat.Prime (d + k / d)}.Infinite := by
  sorry

end OeisA080715
