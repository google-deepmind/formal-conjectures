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
# Permutations with every adjacent product one less than a prime

The sequence counts permutations $p$ of $1,\ldots,n$ for which $p_i p_{i+1}+1$ is prime
whenever $1 \le i < n$. Distinct reversals count separately. The empty permutation contributes
one at $n = 0$.

*References:*
- [A397619](https://oeis.org/A397619)
-/

@[expose] public section

namespace OeisA397619

/-- The number of permutations satisfying the prime condition on consecutive entries. -/
def a (n : ℕ) : ℕ :=
  (List.range' 1 n).permutations'.countP fun p =>
    decide (p.IsChain fun x y => (x * y + 1).Prime)

@[category test, AMS 5 11]
theorem a_0 : a 0 = 1 := by decide

@[category test, AMS 5 11]
theorem a_1 : a 1 = 1 := by decide

@[category test, AMS 5 11]
theorem a_2 : a 2 = 2 := by decide

@[category test, AMS 5 11]
theorem a_3 : a 3 = 2 := by decide

@[category test, AMS 5 11]
theorem a_4 : a 4 = 8 := by decide +kernel

@[category test, AMS 5 11]
theorem a_5 : a 5 = 4 := by decide +kernel

/-- The adjacent pairs give $11,3,5,13$. The endpoints would give $16$. -/
@[category test, AMS 5 11]
theorem valid_order_five :
    List.IsChain (fun x y : ℕ => (x * y + 1).Prime) [5, 2, 1, 4, 3] ∧
      ¬ Nat.Prime (3 * 5 + 1) := by decide

@[category test, AMS 5 11]
theorem invalid_order_three :
    ¬ List.IsChain (fun x y : ℕ => (x * y + 1).Prime) [1, 3, 2] := by decide

/-- Positivity is equivalent to the existence of a permutation with the required adjacencies. -/
@[category API, AMS 5 11]
theorem a_pos_iff (n : ℕ) :
    0 < a n ↔ ∃ p : List ℕ, p.Perm (List.range' 1 n) ∧
      p.IsChain (fun x y => (x * y + 1).Prime) := by
  simp only [a, List.countP_pos_iff, List.mem_permutations', decide_eq_true_eq]

/-- "Conjecture: a(n)>0 for all n." -/
@[category research open, AMS 5 11]
theorem prime_adjacent_products_add_one (n : ℕ) : 0 < a n := by
  sorry

end OeisA397619
