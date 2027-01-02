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
# OEIS A376294

A376294: $a(n)$ is the product of prime power factors $p^e$ of $n$, with the base and exponent
concatenated. It is multiplicative with $a(p^e) = \text{concat}(p, e)$. It is unknown whether
there are any fixed points $a(n) = n$ beyond $n = 1$.

*References:*
- [OEIS A376294](https://oeis.org/A376294)
-/

@[expose] public section

namespace OeisA376294

/-- The number of decimal digits of $n$. -/
def numDigits (n : ℕ) : ℕ := if n = 0 then 1 else (Nat.digits 10 n).length

/-- Concatenation of $p$ and $e$ in decimal representation: $p \cdot 10^{\text{len}(e)} + e$. -/
def concat (p e : ℕ) : ℕ := p * (10 ^ numDigits e) + e

/-- The function $a(n)$ as defined in OEIS A376294. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 1
  else (n.factorization).prod (fun p e => concat p e)

/-- It is unknown whether there are any fixed points $a(n) = n$ beyond $n = 1$. -/
@[category research open, question, AMS 11]
theorem exists_fixed_point_gt_one : ∃ n : ℕ, 1 < n ∧ a n = n := by
  sorry

/-- Test cases for $a(n)$. -/
@[category test, AMS 11]
theorem test_a : a 1 = 1 ∧ a 5 = 51 ∧ a 20 = 1122 := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

end OeisA376294
