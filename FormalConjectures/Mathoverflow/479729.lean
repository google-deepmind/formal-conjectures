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
# Mathoverflow 479729: Strict log-concavity of partitions by number of parts

For integers $n \ge k \ge 0$, let $p(n, k)$ be the number of partitions of $n$ into exactly
$k$ positive integers. Zhi-Wei Sun asks whether
$$p(n, k)^2 > p(n, k - 1)\, p(n, k + 1)$$
holds whenever $1 \le k \le n - 26$, and conjectures that the answer is positive.
As recorded in the question, the inequality follows from the result of DeSalvo and Pak when
$n/2 + 1 \le k \le n - 26$.

*References:*
- [mathoverflow/479729](https://mathoverflow.net/questions/479729).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- S. DeSalvo and I. Pak, *Log-concavity of the partition function*, Ramanujan J. 38 (2015),
  61--73, [arXiv:1310.7982](https://arxiv.org/abs/1310.7982).
-/

@[expose] public section

namespace Mathoverflow479729

/-- The number $p(n, k)$ of partitions of $n$ into exactly $k$ positive parts. -/
def partitionsWithParts (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun P : n.Partition => P.parts.card = k).card

/-- Is the number of partitions of $n$ into exactly $k$ parts strictly log-concave in $k$
whenever $1 \le k \le n - 26$? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_479729 :
    ∀ n k : ℕ, 1 ≤ k → k + 26 ≤ n →
      partitionsWithParts n k ^ 2 >
        partitionsWithParts n (k - 1) * partitionsWithParts n (k + 1) := by
  sorry

end Mathoverflow479729
