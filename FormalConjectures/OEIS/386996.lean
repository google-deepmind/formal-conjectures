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
# OEIS A386996

The sequence A386996 consists of the least positive integer $m$ such that 
$p_{2^m+1} - p_{2^m} = 2n$, where $p_k$ is the $k$-th prime number. 
It is conjectured that for every positive integer $n$, there exists such an $m$. 

*References:*
- [OEIS A386996](https://oeis.org/A386996)
-/

@[expose] public section

namespace OeisA386996

/-- For every positive integer $n$, there exists a positive integer $m$ such that the difference 
between the $(2^m + 1)$-th prime and the $2^m$-th prime is $2n$. Note that using 0-based indexing, 
this corresponds to `Nat.nth Nat.Prime (2 ^ m) - Nat.nth Nat.Prime (2 ^ m - 1)`. -/
@[category research open, AMS 11]
theorem every_even_gap_at_power_of_two_index : 
    ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ 
      Nat.nth Nat.Prime (2 ^ m) - Nat.nth Nat.Prime (2 ^ m - 1) = 2 * n := by 
  sorry

end OeisA386996
