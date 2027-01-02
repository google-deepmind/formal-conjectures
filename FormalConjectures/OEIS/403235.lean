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
# OEIS A403235

Numbers $k \geq 1$ such that there exists $i \geq 1$ where the sum of the squares of $k$ 
consecutive Fibonacci numbers starting from $F_i$ is divisible by $k$. 
The sum $\sum_{m=i}^{i+k-1} F_m^2$ is equal to $F_{i+k-1} F_{i+k} - F_{i-1} F_i$.
It is conjectured that the sequence contains no prime powers $p^n$ with $n \geq 2$ and $p \neq 5$.

*References:*
- [OEIS A403235](https://oeis.org/A403235)
-/

@[expose] public section

namespace OeisA403235

/-- Predicate for $k$ being a member of OEIS A403235: there exists $i \geq 1$ 
such that $k$ divides the sum of squares of $k$ consecutive Fibonacci numbers. -/
def IsA403235 (k : ℕ) : Prop :=
  ∃ i : ℕ, i ≥ 1 ∧ k ∣ ∑ m ∈ Finset.Ico i (i + k), (Nat.fib m)^2

/-- The conjecture states that no prime power $p^n$ with $n \geq 2$ and $p \neq 5$ 
belongs to the sequence A403235. -/
@[category research open, AMS 11]
theorem oeis_a403235_conjecture :
    ∀ p n : ℕ, Nat.Prime p → n ≥ 2 → p ≠ 5 → ¬ IsA403235 (p ^ n) := by
  sorry

/-- $2$ is in A403235: $F_1^2 + F_2^2 = 2$. -/
@[category test, AMS 11]
theorem member_two : IsA403235 2 := by
  refine ⟨1, le_rfl, ?_⟩
  decide

end OeisA403235
