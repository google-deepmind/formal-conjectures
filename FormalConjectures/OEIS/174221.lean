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
public import FormalConjectures.OEIS.«350877»

/-!
# The PrimeLatz map

For even $n$, the map returns $n/2$. For odd $n$, it returns $n+p+q+r$, where
$p<q<r$ are the three smallest primes strictly greater than $n$.

*References:*
- [A174221](https://oeis.org/A174221)
- [A193230](https://oeis.org/A193230) gives the orbit of $1$.
-/

@[expose] public section

namespace OeisA174221

open OeisA350877 (nextPrime)

/-- One step of the PrimeLatz map on nonnegative integers. -/
def a (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2
  else
    let p := nextPrime n
    let q := nextPrime p
    n + p + q + nextPrime q

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide

@[category test, AMS 11]
theorem a_1 : a 1 = 11 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 26 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 36 := by decide +kernel

/-- Even inputs are halved, including the fixed point $0$. -/
@[category API, AMS 11]
theorem a_even (n : ℕ) (h : n % 2 = 0) : a n = n / 2 := by
  simp [a, h]

/-- The prime input $3$ cannot serve as the first prime addend. -/
@[category test, AMS 11]
theorem strict_prime_cutoff : a 3 ≠ 3 + 3 + 5 + 7 := by
  rw [a_3]
  decide

/-- Starting from $4$, two iterations reach $1$. -/
@[category test, AMS 11]
theorem iterate_two_four : a^[2] 4 = 1 := by decide

/--
"Related to the PrimeLatz conjecture, which states that if this map k -> a(k) is iterated,
starting at any n >= 0, then the trajectory will eventually enter a loop."
— [A174221](https://oeis.org/A174221).
-/
@[category research open, AMS 11]
theorem primelatz : ∀ n : ℕ, ∃ i j : ℕ, i < j ∧ a^[i] n = a^[j] n := by
  sorry

end OeisA174221
