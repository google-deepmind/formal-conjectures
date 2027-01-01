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
# Mathoverflow 501545

For a positive integer $n$, let $s(n)$ be the smallest positive integer $m$ such that
$(p_1-1)^2,\dots,(p_n-1)^2$ are pairwise incongruent modulo $m$, where $p_k$ is the $k$-th
prime. Zhi-Wei Sun conjectures that $s(n)=p_{n+1}$ for every $n>2$ other than $4$ and $9$.

*References:*
- [mathoverflow/501545](https://mathoverflow.net/questions/501545), asked by user
  [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [A387959](https://oeis.org/A387959)
- [A387947](https://oeis.org/A387947)
-/

@[expose] public section

namespace Mathoverflow501545

/-- The smallest positive modulus $m$ for which $(p_1-1)^2,\dots,(p_n-1)^2$ are pairwise
incongruent modulo $m$. The expression `Nat.nth Nat.Prime i` denotes the prime of index
$i+1$, starting with $2$ at index $0$. -/
noncomputable def s (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ i < n, ∀ j < n, i ≠ j →
    ¬ (Nat.nth Nat.Prime i - 1) ^ 2 ≡ (Nat.nth Nat.Prime j - 1) ^ 2 [MOD m]}

/-- For every $n>2$ with $n\ne 4$ and $n\ne 9$, the separating modulus $s(n)$ equals
$p_{n+1}$. -/
@[category research open, AMS 11]
theorem mathoverflow_501545 :
    ∀ n : ℕ, 2 < n → n ≠ 4 → n ≠ 9 → s n = Nat.nth Nat.Prime n := by
  sorry

/-- Sun's equivalent Conjecture B: for every composite $m>5$ other than $9$ and $25$, there
are distinct primes $p,q<m$ such that $(p-1)^2\equiv(q-1)^2\pmod m$. -/
@[category research open, AMS 11]
theorem mathoverflow_501545.variants.composite :
    ∀ m : ℕ, 5 < m → ¬ m.Prime → m ≠ 9 → m ≠ 25 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p < m ∧ q < m ∧
        (p - 1) ^ 2 ≡ (q - 1) ^ 2 [MOD m] := by
  sorry

end Mathoverflow501545
