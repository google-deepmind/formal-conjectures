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
# Mathoverflow 438304: Powers of two in a subsequence indexed by sums of odd divisors

Let $a(n)=\sum_{k=1}^n d_{\mathrm{odd}}(k)$, where $d_{\mathrm{odd}}(k)$ is the number of odd
divisors of $k$ (OEIS A060831). Let $c(1)<c(2)<\cdots$ be the even positive integers $k$ such that
$b(k,\lfloor\log_2 k\rfloor+1)\equiv0\pmod k$, where $b(k,0)=k$ and
$b(k,j)=2b(k,j-1)-2^{j-1}$. This file formalizes the conjecture that $c(a(n))=2^n$.

The question also conjectures that $c$ is a subsequence of OEIS A082662. That first conjecture
was addressed in the comments and is not included here.

*References:*
- [mathoverflow/438304](https://mathoverflow.net/questions/438304).
- [OEIS A060831](https://oeis.org/A060831).
-/

@[expose] public section

namespace Mathoverflow438304

/-- OEIS A060831: $a(n)=\sum_{k=1}^n \#\{d\mid k : d\text{ is odd}\}$. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, (k.divisors.filter Odd).card

/-- The iteration $b(n,0)=n$ and $b(n,k)=2b(n,k-1)-2^{k-1}$ for $k\ge1$. -/
def b (n : ℕ) : ℕ → ℤ
  | 0 => n
  | k + 1 => 2 * b n k - 2 ^ k

/-- The even positive integers $k$ such that
$b(k,\lfloor\log_2 k\rfloor+1)\equiv0\pmod k$. -/
def InC (k : ℕ) : Prop :=
  0 < k ∧ Even k ∧ (k : ℤ) ∣ b k (Nat.log 2 k + 1)

/-- The increasing enumeration $c(1)<c(2)<\cdots$ of the elements satisfying \`InC\`.
The value at index $0$ is unused. -/
noncomputable def c (n : ℕ) : ℕ :=
  Nat.nth InC (n - 1)

/-- For every positive integer $n$, $c(a(n))=2^n$. -/
@[category research open, AMS 11]
theorem mathoverflow_438304 :
    ∀ n : ℕ, 0 < n → c (a n) = 2 ^ n := by
  sorry

end Mathoverflow438304
