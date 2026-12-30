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
# OEIS A090493

Let $a(n)$ be the least $k$ such that $n^k$ contains all digits from 0 through 9 in base 10,
or 0 if no such $k$ exists. It is conjectured that $a(n) = 0$ if and only if $n$ is a
power of 10.

*References:*
- [OEIS A090493](https://oeis.org/A090493)
-/

@[expose] public section

namespace OeisA090493

/-- Check if a natural number contains all digits 0-9 in base 10. -/
def IsPandigital (m : ℕ) : Prop :=
  ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 m

/--
The conjecture that $n^k$ is pandigital for some $k$ if and only if $n$ is not a power of 10.
If $n = 10^e$, then $n^k = 10^{ek}$, whose digits are a 1 followed by $ek$ zeros,
missing digits 2-9.
-/
@[category research open, AMS 11]
theorem pandigital_power_iff_not_power_ten (n : ℕ) (h : 1 ≤ n) :
    (∃ k : ℕ, IsPandigital (n ^ k)) ↔ ¬ ∃ e : ℕ, n = 10 ^ e := by
  sorry

end OeisA090493
