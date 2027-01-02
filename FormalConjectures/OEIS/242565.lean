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
# OEIS A242565

It is unknown whether there are infinitely many positive integers $k$ such that
$(k! + 1) / (k + 1)$ is prime.

*References:*
- [OEIS A242565](https://oeis.org/A242565)
-/

@[expose] public section

namespace OeisA242565

/-- There are infinitely many positive integers $k$ such that $(k! + 1) / (k + 1)$ is prime. -/
@[category research open, AMS 11]
theorem infinite_factorial_quotient_prime :
    {k : ℕ | 0 < k ∧ (k + 1) ∣ (Nat.factorial k + 1) ∧
      Nat.Prime ((Nat.factorial k + 1) / (k + 1))}.Infinite := by
  sorry

end OeisA242565
