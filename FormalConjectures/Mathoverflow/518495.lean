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
# Mathoverflow 518495

Can a polynomial whose roots are the first $n$ primes share a root with a higher derivative?

Let $p_1 = 2 < p_2 = 3 < \cdots$ be the primes and $f_n(x) = \prod_{j=1}^n (x - p_j)$. The
conjecture says that $\gcd(f_n, f_n^{(k)}) = 1$ for every $1 \le k \le n$. It has been checked
for all $n \le 100000$.

*References:*
- [mathoverflow/518495](https://mathoverflow.net/questions/518495)
-/

@[expose] public section

open Polynomial

namespace Mathoverflow518495

/-- The polynomial $f_n(x) = \prod_{j=1}^n (x - p_j) \in \mathbb{Q}[x]$. -/
noncomputable def primeRootPoly (n : ℕ) : ℚ[X] :=
  ∏ j ∈ Finset.range n, (X - C (Nat.nth Nat.Prime j : ℚ))

/--
Conjecture: for every $n \ge 1$ and every $1 \le k \le n$, the polynomial $f_n$ and its $k$-th
derivative are coprime in $\mathbb{Q}[x]$.
-/
@[category research open, AMS 11 12]
theorem mathoverflow_518495 (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsCoprime (primeRootPoly n) (derivative^[k] (primeRootPoly n)) := by
  sorry

end Mathoverflow518495
