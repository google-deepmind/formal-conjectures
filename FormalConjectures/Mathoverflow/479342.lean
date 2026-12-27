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
# Mathoverflow 479342: Log-concavity of partition polynomials at even indices

For a positive integer $n$, let $p(n,k)$ be the number of partitions of $n$ into exactly $k$
parts, and let $p_n(x)=\sum_{k=1}^n p(n,k)x^{k-1}$. Zhi-Wei Sun asks whether all coefficients of
$p_{2n}(x)^2-p_{2n-1}(x)p_{2n+1}(x)$ are nonnegative for every positive integer $n$.

*References:*
- [mathoverflow/479342](https://mathoverflow.net/questions/479342).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow479342

open Polynomial

/-- The number $p(n,k)$ of partitions of $n$ into exactly $k$ positive parts. -/
def partitionsWithParts (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun P : n.Partition => P.parts.card = k).card

/-- The polynomial $p_n(x)=\sum_{k=1}^n p(n,k)x^{k-1}$. -/
noncomputable def partitionPoly (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.Icc 1 n, C (partitionsWithParts n k : ℤ) * X ^ (k - 1)

/-- Is it true that for every positive integer $n$, all coefficients of
$p_{2n}(x)^2-p_{2n-1}(x)p_{2n+1}(x)$ are nonnegative? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_479342 :
    ∀ n : ℕ, 0 < n → ∀ j : ℕ,
      0 ≤ (partitionPoly (2 * n) ^ 2 -
        partitionPoly (2 * n - 1) * partitionPoly (2 * n + 1)).coeff j := by
  sorry

end Mathoverflow479342
