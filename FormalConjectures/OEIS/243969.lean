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
# OEIS A243969

The sequence A243969 describes integers $j$ not of the form $3m+2$ such that for any integer $k > 0$,
$j \cdot 10^k + 1$ has a divisor in the set $\{7, 11, 13, 37\}$. The value 7666 is the only remaining
base 10 Sierpiński candidate below 9175, and it is unknown whether $7666 \cdot 10^k + 1$ is always
composite for all $k > 0$.

*References:*
- [OEIS A243969](https://oeis.org/A243969)
-/

@[expose] public section

namespace OeisA243969

/-- 
It is conjectured that for all $k > 0$, the number $7666 \cdot 10^k + 1$ is composite, 
which would make 7666 a Sierpiński number in base 10.
-/
@[category research open, AMS 11]
theorem sierpinski_candidate_7666 : ∀ k : Nat, 0 < k → ¬ Nat.Prime (7666 * 10 ^ k + 1) := by
  sorry

/-- 
Verify that $7666 \cdot 10^1 + 1$ is composite.
$7666 \cdot 10 + 1 = 76661 = 7 \cdot 10951 + 4$. Actually, $76661 = 11 \times 6969 + 2$.
Checking small divisors: $76661$ is divisible by $13$ is $76661 / 13 = 5897$.
-/
@[category test, AMS 11]
theorem example_k_1 : ¬ Nat.Prime (7666 * 10 ^ 1 + 1) := by
  have h : 7666 * 10 ^ 1 + 1 = 76661 := by norm_num
  rw [h]
  intro hp
  have h_div : 76661 = 13 * 5897 := by norm_num
  rw [h_div] at hp
  apply Nat.not_prime_mul (by norm_num) (by norm_num) hp

end OeisA243969
