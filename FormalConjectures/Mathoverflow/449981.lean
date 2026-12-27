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
# Mathoverflow 449981: Recursion for partitions of $m^n-1$ into powers of $m$

The question conjectures that a simple recursive array counts the partitions of $m^{n+1}-1$
into powers of $m$. We state it for integer bases $m\ge 2$, for which the powers of $m$ are
distinct and positive.

*References:*
- [mathoverflow/449981](https://mathoverflow.net/questions/449981).
-/

@[expose] public section

namespace Mathoverflow449981

/-- The number of partitions of $m^n-1$ into parts that are powers of $m$. -/
noncomputable def a (n m : ℕ) : ℕ :=
  Nat.card {P : Nat.Partition (m ^ n - 1) // ∀ x ∈ P.parts, ∃ k : ℕ, x = m ^ k}

/-- The array with $R(0,m,q)=1$ and
$R(n+1,m,q)=\sum_{j=0}^{m(q+1)-1}R(n,m,j)$. -/
def R : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | n + 1, m, q => ∑ j ∈ Finset.range (m * (q + 1)), R n m j

/-- For every $n\ge 0$ and every integer $m\ge 2$, $R(n,m,0)$ equals the number of partitions
of $m^{n+1}-1$ into powers of $m$. -/
@[category research open, AMS 5 11]
theorem mathoverflow_449981 :
    ∀ n m : ℕ, 2 ≤ m → R n m 0 = a (n + 1) m := by
  sorry

end Mathoverflow449981
