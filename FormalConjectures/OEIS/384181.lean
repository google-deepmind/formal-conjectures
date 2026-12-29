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
# OEIS A384181

It is unknown whether there exists a prime $p$ such that $k! + p$ is composite
for all $k \ge 0$.

*References:*
- [OEIS A384181](https://oeis.org/A384181)
-/

@[expose] public section

namespace OeisA384181

/--
There exists a prime $p$ such that $k! + p$ is composite for all integers $k \ge 0$.
-/
@[category research open, question, AMS 11]
theorem oeis_A384181 :
    ∃ p : ℕ, Nat.Prime p ∧ ∀ k : ℕ, ¬ Nat.Prime (k.factorial + p) := by
  sorry

end OeisA384181
