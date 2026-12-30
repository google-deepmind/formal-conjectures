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
# OEIS A019565

The sequence $a(n)$ maps a natural number $n$ to the product of primes indexed by the positions
of the bits set to 1 in its binary representation. Specifically, if $n = \sum_{k \in I} 2^k$, then
$a(n) = \prod_{k \in I} p_k$, where $p_k$ is the $(k+1)$-th prime number (using 0-based indexing for
bits and 1-based indexing for primes, i.e., $p_0=2, p_1=3, \dots$).

It is known that there are no fixed points and no cycles of odd length. It is conjectured that
there are no finite cycles of any length.

*References:*
- [OEIS A019565](https://oeis.org/A019565)
-/

@[expose] public section

namespace OeisA019565

/-- The function $a(n)$ as defined by the product of primes at indices of binary digits. -/
noncomputable def a (n : ℕ) : ℕ :=
  List.prod <| (List.range (n.log2 + 1)).filterMap (fun k =>
    if Nat.testBit n k then some (Nat.nth Nat.Prime k) else none)

/-- The $m$-th iterate of $a$. -/
noncomputable def iterA (n : ℕ) (m : ℕ) : ℕ :=
  a^[m] n

/-- Conjecture: iterating `a` never returns to a previously visited value, for any start `n`. -/
@[category research open, AMS 11]
theorem no_finite_cycles_of_a : ∀ n : ℕ, ∀ i j : ℕ, i < j → iterA n i ≠ iterA n j := by
  sorry

end OeisA019565
