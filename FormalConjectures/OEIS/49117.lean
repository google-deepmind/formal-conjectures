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
# OEIS A049117

A049117 is the sequence of smallest numbers which when the Euler totient function 
is repeatedly applied, have not reached a power of 2 in `n` steps. 
It is conjectured that every term in this sequence is either a prime number or 
a power of 3.

*References:*
- [OEIS A049117](https://oeis.org/A049117)
-/

@[expose] public section

namespace OeisA049117

/-- Iterate the Euler totient function `k` times. -/
def iterPhi (k : ℕ) (m : ℕ) : ℕ := (Nat.totient^[k]) m

/-- `IsTerm n m` holds if `m` is the smallest integer such that applying the totient 
function up to `n` times does not yield a power of 2, while all smaller integers 
reach a power of 2 within `n` steps. -/
def IsTerm (n m : ℕ) : Prop :=
  1 ≤ m ∧
  (∀ k, k ≤ n → ∀ j, iterPhi k m ≠ 2^j) ∧
  (∀ m', 1 ≤ m' → m' < m → ∃ k ≤ n, ∃ j, iterPhi k m' = 2^j)

/-- Conjecture: All terms in the sequence A049117 are either primes or powers of 3. -/
@[category research open, AMS 11]
theorem conjecture_oeis_a049117 :
    ∀ n m : ℕ, IsTerm n m → (m.Prime ∨ ∃ j, m = 3^j) := by
  sorry

end OeisA049117
