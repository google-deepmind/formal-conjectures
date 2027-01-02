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
# OEIS A400792

The sequence $a(n)$ is defined by $a(1) = 1$. For $n > 1$, $a(n)$ is the smallest positive integer
not in $\{a(1), \dots, a(n-1)\}$ such that 
$|\{i < n : a(i) < a(n) \land \gcd(a(i), a(n)) = 1\}| - 
 |\{i < n : a(i) > a(n) \land \gcd(a(i), a(n)) > 1\}| = 1$.

It is conjectured that this sequence is a permutation of the positive integers.

*References:*
- [OEIS A400792](https://oeis.org/A400792)
-/

@[expose] public section

namespace OeisA400792

/-- `k` is a candidate for the term at position `n > 1`: it is a positive integer not among the
earlier terms `a 1, ..., a (n-1)`, and the number of earlier terms smaller than `k` and coprime to
`k`, minus the number of earlier terms larger than `k` that share a factor with `k`, equals `1`. -/
def IsNextTerm (a : ℕ → ℕ) (n : ℕ) (k : ℕ) : Prop :=
  0 < k ∧ (∀ i ∈ Finset.Icc 1 (n - 1), a i ≠ k) ∧
  ((Finset.Icc 1 (n - 1)).filter (fun i => a i < k ∧ Nat.Coprime (a i) k)).card =
    ((Finset.Icc 1 (n - 1)).filter (fun i => k < a i ∧ ¬ Nat.Coprime (a i) k)).card + 1

/-- A sequence `a` (indexed from `1`) is the sequence A400792 if `a 1 = 1` and, for every `n > 1`,
`a n` is the smallest candidate for position `n`. -/
def IsSeq (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n, 1 < n → IsNextTerm a n (a n) ∧ ∀ k, IsNextTerm a n k → a n ≤ k

/-- Conjecture: The sequence defined by the greedy algorithm is a permutation of $\mathbb{N}^+$. -/
@[category research open, AMS 11]
theorem oeis_a400792_is_permutation :
    ∀ (a : ℕ → ℕ), IsSeq a → ((∀ m n : ℕ, 0 < m → 0 < n → a m = a n → m = n) ∧
      ∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧ a n = k) := by
  sorry

end OeisA400792
